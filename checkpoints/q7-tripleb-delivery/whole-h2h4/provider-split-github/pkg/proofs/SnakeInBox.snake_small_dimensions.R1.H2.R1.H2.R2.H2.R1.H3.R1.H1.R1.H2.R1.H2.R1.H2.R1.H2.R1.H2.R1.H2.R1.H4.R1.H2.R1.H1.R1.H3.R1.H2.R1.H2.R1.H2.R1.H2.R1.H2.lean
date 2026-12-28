import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1b6334658c3)) (.fork (leaf 0x10815f) (leaf 0xc4581300))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x10e195) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1f23646b899)) (.fork (leaf 0x1e61d439863) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x2102202402803004)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1c2344668c9)) (.fork (leaf 0xf21a433865) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1e639c718a3)) (.fork (leaf 0x2022043f879) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x1da3ac568ab)) (leaf 0x1fa2f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1de344678c7)) (.fork (leaf 0x1ca19431845) (leaf 0x123896))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x2023c4748d1)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1021e43b859) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ba35462855)) (.fork (leaf 0xda1ac3284d) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1622b4558a5) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1d239c728c9)) (.fork (leaf 0x11318d) (leaf 0x12163b272))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x11a804)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(bitC h 46 0 3 (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1a23346284d)) (.fork (leaf 0xd619431823) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1422644b889) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1b634c4d85b)) (.fork (leaf 0xf21dc39837) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1b635c69853)) (.fork (leaf 0x1d21a432849) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1622a453889) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1922a444809) (leaf 0x13783e))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0x1b235c6a8d3)) (leaf 0x2023045e8b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x2023846c8d1)) (.fork (leaf 0xf61cc3585b) (leaf 0x10e615266))) (.fork (.fork (leaf 0xe615429813) (leaf 0xd219c32863)) (.fork (leaf 0x1822e45a839) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xde1ac3384f) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1a228448889) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xbcd722e2)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 3 5 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1b633c6588b)) (.fork (leaf 0x1021842c821) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1f63746d89b)) (.fork (leaf 0xf21d439855) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x14620c11803)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1b6354698c3)) (.fork (leaf 0xf21a433829) (leaf 0x128820))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x16a2b452825) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x1d239462865)) (.fork (leaf 0x14624c41803) (leaf 0x1368bc))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1ea3946a8c5)) (leaf 0x1fe2fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1de33c6384f)) (.fork (leaf 0x1ca1a432845) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x17e27c4b88f) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xfa1ec3983b) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xa213c2684b)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1b235c69897)) (.fork (leaf 0xda1942682d) (leaf 0x12c828))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1da2b45288d) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x103133) (leaf 0x1d239454869)) (.fork (leaf 0x12223c46889) (leaf 0x125643274))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xb7d68236)) (leaf 0x1ce33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 1 (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 2 2 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ba3344684d)) (.fork (leaf 0xe619c31823) (leaf 0x122814))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1b22e44c889) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1ee1dc33837) (leaf 0x105e04406))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x15a29416825)) (.fork (leaf 0x17e2e45b837) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ea35469855)) (.fork (leaf 0x1d61ec35863) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x101147) (leaf 0x2023e47a8d9)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1d239c53867)) (.fork (leaf 0x19626c45883) (leaf 0x1388c0))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x1ee3cc738e3)) (leaf 0x1a632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1c2344678c9)) (.fork (leaf 0xee1bc33847) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1c22844f821) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1d6394718c3)) (.fork (leaf 0x104a07) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x1ea3545a895)) (.fork (leaf 0x17e2ec4d83b) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1f23646b8d5)) (.fork (leaf 0x108a0f) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x4e01c)) (.fork (leaf 0x1e22c456831) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1a626c49883) (leaf 0x12be50278))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xc0d7a2f2)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 93 [95, 77, 29] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 4 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1d63346588b)) (.fork (leaf 0x1021842f859) (leaf 0xc658523e))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x16e2644b893) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1101d9)) (.fork (leaf 0x1e61cc31833) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xe21a433849) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x16a2b4548a5) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1d2394718c5)) (.fork (leaf 0x20220438841) (leaf 0x114e22442))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x17e2ec5b8b3)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1de3446788f)) (.fork (leaf 0x1ca1b434865) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ee3d479873)) (.fork (leaf 0x17e2844f89b) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1021e434859) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xc214426811) (leaf 0x20230440841)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xe21b43284d) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1f63cc758db)) (.fork (leaf 0x17a2b45588d) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1d239c54869)) (.fork (leaf 0x19e27c4788b) (leaf 0x12363f272))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xb5d64234)) (leaf 0x388350660c818a30842044))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 79 [80, 77, 95] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 86 [85, 94, 70] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 1 5 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1a23344684d)) (.fork (leaf 0xd619c31843) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1da3945686d)) (.fork (leaf 0x1722644a889) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1c23746d8d5)) (.fork (leaf 0xee1cc33837) (leaf 0x131832))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1e636c698c3)) (.fork (leaf 0x1d61b43584b) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1d22a452889) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1de3a473867)) (.fork (leaf 0x13623c45883) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x1d239c728e3)) (leaf 0x18e31461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1c2344678cd)) (.fork (leaf 0xee1bc33863) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1f63cc69873)) (.fork (leaf 0x1822844f891) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1e639c728e3)) (.fork (leaf 0xf61ac2d83b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xb215429845) (leaf 0x2023f44087d)) (.fork (leaf 0x1722d44c839) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xfe1bc3382f) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x5)) (.fork (leaf 0x1822c456891) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1de3ac7186b)) (.fork (leaf 0x16625449883) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x11d88a)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1d636c6588b)) (.fork (leaf 0xce19431843) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x102139) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1be36c4d85b)) (.fork (leaf 0xf21d432855) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x15222414809)) (.fork (leaf 0x1ea2f45a895) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x1e635469893)) (.fork (leaf 0x1d21c434865) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x15224444809) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1a233c668cb)) (leaf 0x37c3f8600bf1742d85703e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1f63dc798e3)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1be35c4f85f)) (.fork (leaf 0xfe1ec3985b) (leaf 0x10d613266))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1a233c2884f)) (.fork (leaf 0x1722dc54839) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1be35c69897)) (.fork (leaf 0x10716d) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xb613425843) (leaf 0x2023f47d8dd)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x1101e9)) (.fork (leaf 0x14224446889) (leaf 0x126645274))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xb9d6c236)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 90 [94, 74, 122] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(low h 95 [96, 93, 91, 87, 127, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(bitC h 53 0 3 (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 2 6 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x10a163) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x2023c4778e9)) (.fork (leaf 0x17627c4d88b) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ba3546685d)) (.fork (leaf 0x106a0b) (leaf 0x132834))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x620bc1682b)) (.fork (leaf 0x17e2dc4b837) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1b235462855)) (.fork (leaf 0x1d61ac2582b) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x109147) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1d62ec568ab) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ce31c53867)) (.fork (leaf 0x19a2b44888d) (leaf 0x11f637270))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xb1d5c2b6)) (leaf 0x1aa334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1c234467851)) (.fork (leaf 0x398370680ce18823026) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1c629c51883) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1021fc3b85f) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1f62ec4d83b) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1c23646b899)) (.fork (leaf 0xee1d439833) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x10914b) (leaf 0x5b036)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1f63ac6586b)) (.fork (leaf 0x16a25449815) (leaf 0x12de54278))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0xc2d7e23c)) (leaf 0x1b633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(bitC h 48 0 4 (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 0 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 93 [77, 125, 29] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(bitC h 36 0 4 (by decide)),(filled h 26 (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(inc h 5 3 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1d636c668cb)) (.fork (leaf 0x10aa13) (leaf 0x11f80e))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x114195) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1b235c4c859)) (.fork (leaf 0x1e61dc39833) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x2402803004003004)) (.fork (leaf 0x1e62d4598a3) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1c234466891)) (.fork (leaf 0xd219c32829) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1e63ac718a3)) (.fork (leaf 0x2022043c861) (leaf 0x114621440))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1722dc5a8b3)) (leaf 0x1fa2f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1a233c6384f)) (.fork (leaf 0xda1a432845) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x10d19b) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1021e43a859) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1722dc1c837)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1ba3544a855)) (.fork (leaf 0xda1ac2682d) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1fe3ec758db)) (.fork (leaf 0x15a2ac5288d) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1e23a4738c9)) (.fork (leaf 0x19e2444788b) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xb4d62234)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(conC h 4 (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(bitC h 9 1 3 (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(bitC h 12 1 0 (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 1 3 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1ba3446688d)) (.fork (leaf 0xe619431823) (leaf 0x121892))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x1da394668ad)) (.fork (leaf 0x1b22644b889) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1f636c4d85b)) (.fork (leaf 0xfe1dc39867) (leaf 0x103e00260))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0xde13c1780f)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1e635c69893)) (.fork (leaf 0x1d61b435863) (leaf 0x129822))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1622a452889) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x13623445883) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x105159) (leaf 0x1ee3cc6b8d3)) (leaf 0x202304588a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xee1a433847) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1c22844f899) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xf61cc2d83b) (leaf 0x134838))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x2023c440871)) (.fork (leaf 0x1722d454839) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xde1ac2782f) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1e22c4568a9) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1f63b47586b)) (.fork (leaf 0x12e25449883) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xbdd742e6)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(bitC h 43 0 2 (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 3 7 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1d633c6584b)) (.fork (leaf 0xd619c32863) (leaf 0x120810))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1ae27c4b893) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ba36c4d85b)) (.fork (leaf 0xfa1d439855) (leaf 0x1308b0))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x12222408809)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1b635469893)) (.fork (leaf 0x1d21a433849) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x18628c41803) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x1de39c678c7)) (leaf 0x1fe2fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1de37c6784f)) (.fork (leaf 0x1ca19422825) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1ea3cc69873)) (.fork (leaf 0x17e27c4781f) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1be35c6785f)) (.fork (leaf 0xfa1ec3583b) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x102151) (leaf 0xbe16c2784b)) (.fork (leaf 0x1822e45b8a9) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1b235c63897)) (.fork (leaf 0x2d83b03e0700da1a82602c) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x10ea1b)) (.fork (leaf 0x1da2b44682d) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x108133) (leaf 0x3d03e0748e61c832054068)) (.fork (leaf 0x16224447889) (leaf 0x125e44274))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xb8d6a236)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(bitC h 39 0 0 (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(low h 54 [53, 56, 62, 38, 22, 118] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 3 (by decide)),(low h 116 [115, 114, 124, 100, 84, 52] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 2 4 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xe61ac31823) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x17627c4d893) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1c23746a8cd)) (.fork (leaf 0x104177) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xde19c17827)) (.fork (leaf 0x1ee2e45b837) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ba3646a855)) (.fork (leaf 0x1d61ec3584b) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x105147) (leaf 0x2023e4748b9)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1de39c53867)) (.fork (leaf 0x15a2444688b) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0xb0d5a2b2)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1a233c64851)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1c629451883) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1e6394718c3)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1762cc4d83b) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1b235c6a859)) (.fork (leaf 0x1021c434831) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x10314b) (leaf 0x5702e)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1d638c5586b)) (.fork (leaf 0x16a2644a893) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x11e80c)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(prev h 0 2 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 93 [89, 77, 29] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(bitC h 36 0 1 (by decide)),(filled h 22 (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1d633c658c3)) (.fork (leaf 0x1021842f821) (leaf 0xc758723e))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1e23b4758cd)) (.fork (leaf 0x16e27c4c897) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x102121) (leaf 0x1ba36c6989b)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x11620c05803)) (.fork (leaf 0x1e62dc59893) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1d21c434867) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1ea394718c5)) (.fork (leaf 0x14622c41803) (leaf 0x115623444))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1ba354668c5)) (leaf 0x1822fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1de33c6584f)) (.fork (leaf 0x1ca1d434865) (leaf 0x124818))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1f63d4798d3)) (.fork (leaf 0x17e27c4d897) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1021e42c839) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xe214426811) (leaf 0xea1942a845)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1b235c698c7)) (.fork (leaf 0xfa1b43284d) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1f63cc7587b)) (.fork (leaf 0x15a2ac4682d) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1f23a4728a9)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xb6d66234)) (leaf 0x19e324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 0 (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 1 7 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1da3746688d)) (.fork (leaf 0x1c61ac33863) (leaf 0xced96242))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1722844c889) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1ee1dc39837) (leaf 0x105603262))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x14227c1081f)) (.fork (leaf 0x17e2e45b897) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x1d61bc35863) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1d22c454889) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ee3a473867)) (.fork (leaf 0x19623c45883) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x1ea3cc728e3)) (leaf 0x1a631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1a233c66891)) (.fork (leaf 0xee19c31827) (leaf 0x12689c))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1e638c69873)) (.fork (leaf 0x14227c48821) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ce394718a3)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x110619430))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x1da3345688d)) (.fork (leaf 0x17e2f45d83b) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1de1bc3382f) (leaf 0x12e82c))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x7)) (.fork (leaf 0x1e22c456891) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1f63bc7586b)) (.fork (leaf 0x13625c49883) (leaf 0x13c848))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xbfd782ee)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 93 [94, 95, 29] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(prev h 4 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ba3346584d)) (.fork (leaf 0xe61ac32863) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1b634c6585b)) (.fork (leaf 0x1ea1d432855) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x7a0b40e80d)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xf21a432829) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x10d1a7) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x15226444809) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x1de3ac678cb)) (leaf 0x2023045f8b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x390360680ca18822024) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1f63dc798b3)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x2023846e8d9)) (.fork (leaf 0xfe1ec3583b) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xf61cc2d853)) (.fork (leaf 0x1822e45a8a9) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1ae34c63897)) (.fork (leaf 0xe21bc3382f) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1f63bc768eb)) (.fork (leaf 0x1a224446889) (leaf 0x126e4648a))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xbbd702de)) (leaf 0x1ce35c678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 3 3 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1ca1b432863) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x2023c4778b1)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x10e1dd)) (.fork (leaf 0x1021e43b875) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x7e0ec1782b)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1ea3646a855)) (.fork (leaf 0xe21b435865) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1d62ec558a3) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1e23a4738e5)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x139842))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xb2d5e2ba)) (leaf 0x1ca354628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1e234467851)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x12781e))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1d639c718a3)) (.fork (leaf 0x1021fc2f83f) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1822f45d8b5) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1e61ec3a873) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x6b056)) (.fork (leaf 0x1762d4598a3) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1aa2d44a815) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x10415f) (leaf 0xc357f2fc)) (leaf 0x19e3346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 0 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(bitC h 46 0 1 (by decide)),(prev h 5 4 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1d6334658c3)) (.fork (leaf 0x10915f) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x10f195) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1f23646b859)) (.fork (leaf 0x1e61d439833) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x610a212422843084)) (.fork (leaf 0x1762d459833) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1e2344668c9)) (.fork (leaf 0xd219c32849) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x16a2b4528a3) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1e63ac718c3)) (.fork (leaf 0x2022043f871) (leaf 0x11462126a))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1f63ac5d8ab)) (leaf 0x1822f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1a233c6388f)) (.fork (leaf 0xea1b434865) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3343685d09c1362484501a) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1021e43b839) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xf61cc1d833)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ea3746a855)) (.fork (leaf 0xda1ac3282d) (leaf 0x12b826))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1622b45582d) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1d239c728a9)) (.fork (leaf 0x13e2444788b) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xb4561234)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(bitC h 46 0 4 (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 77 [78, 73, 69, 93, 109, 13] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 1 2 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1da374688cd)) (.fork (leaf 0xe619431843) (leaf 0x121812))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1722644b889) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1f636c6585b)) (.fork (leaf 0xf21dc33837) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1e635c698c3)) (.fork (leaf 0x1d21a432829) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1722a453889) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1d239c718a7)) (.fork (leaf 0x11e23445883) (leaf 0x1378be))) (.fork (.fork (leaf 0x102159) (leaf 0x1be36c6b8d3)) (leaf 0x2023045c8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1ce1a433863) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1822844f899) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x202384688a1)) (.fork (leaf 0xf61cc3583b) (leaf 0x10e615428))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xee1cc33863)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xde1ac3382f) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x2023fc778bf)) (.fork (leaf 0x1822c4568a9) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1f63b4758cb)) (.fork (leaf 0x1a22c448889) (leaf 0x128649276))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xbd5732e4)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(bitC h 43 0 0 (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 3 6 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1d633c6588b)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xc8589310))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1da3ac728cd)) (.fork (leaf 0x16e27c4b893) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1f63746d85b)) (.fork (leaf 0xfa1d439865) (leaf 0x130830))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x18620c21803)) (.fork (leaf 0x1722d452895) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1d21e434867) (leaf 0x1288a0))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1ea3945a875)) (.fork (leaf 0x16e2a4538a3) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1ea39462865)) (.fork (leaf 0x18624c41803) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x1be35c678c7)) (leaf 0x1fe2fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x19e31c4784f)) (.fork (leaf 0xea1b432825) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1ea3cc71873)) (.fork (leaf 0x13e25c4781f) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1be35c6789f)) (.fork (leaf 0xfa1ec3585b) (leaf 0x10c611266))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0xba16c2684b)) (.fork (leaf 0x1722dc5a839) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1da1b43284d) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x15a2944682d) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x105133) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x14224447889) (leaf 0x125643484))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xb8569236)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 50 [54, 58, 18] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 2 (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 2 3 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xe61ac31843) (leaf 0x122894))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1de3ac738cf)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ba36c6685d)) (.fork (leaf 0x2ec3d83f0780ee1c82b036) (leaf 0x106605262))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x7e0dc17827)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1aa34c4a855)) (.fork (leaf 0x1d61ac3184b) (leaf 0x12a824))) (.fork (.fork (leaf 0x104147) (leaf 0x2023e4748d9)) (.fork (leaf 0x1762b4558a3) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1ee39c71867)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x1f63cc758e3)) (leaf 0x1c634c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1e2344678c9)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x14e29451883) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1d6394718a3)) (.fork (leaf 0x1021f43d875) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x1be35c4f897)) (.fork (leaf 0x1762cc5583b) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1b235c6a899)) (.fork (leaf 0x1021c437851) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0x4f01e)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1d638c6586b)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x12c651278))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xc157b2f4)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(low h 59 [60, 57, 63, 43, 27, 123] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 93 [89, 85, 29] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(prev h 4 7 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1b633c658c3)) (.fork (leaf 0x1021842f851) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1ae2644b893) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x1be3746d85b)) (.fork (leaf 0x1e61cc29833) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1e62dc598a3) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1ae354698c3)) (.fork (leaf 0xe21a433829) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1da39471865)) (.fork (leaf 0x12622c41803) (leaf 0x11562326a))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1ee3cc5b8b3)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1de3446784f)) (.fork (leaf 0xea1a432825) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1f63d4798e3)) (.fork (leaf 0x14227c4b88f) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1021e434839) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xda19426845)) (.fork (leaf 0x1822e45b8b5) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1be3646b8d3)) (.fork (leaf 0xe21b43282d) (leaf 0xf15db256))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1f63cc758bb)) (.fork (leaf 0x17a2b45582d) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1e23a4728c9)) (.fork (leaf 0x19e27c4780f) (leaf 0x13a844))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xb6565234)) (leaf 0x10f1c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 1 6 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x19a3144684d)) (.fork (leaf 0xd619c31823) (leaf 0xce595242))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1b22644a889) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x14a19414825) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1ee1dc39867) (leaf 0x1318b2))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x13e25c0f817)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1e636c69893)) (.fork (leaf 0x1d61b43582b) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1722c454889) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x15623c45883) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x1da3ac728e3)) (leaf 0x19631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1e2344678cd)) (.fork (leaf 0x1ce1bc33863) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1f63cc59873)) (.fork (leaf 0x1c22844f891) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1ce394718c3)) (.fork (leaf 0x1f61ec3583b) (leaf 0x110619268))) (.fork (.fork (leaf 0xb215429815) (leaf 0x2023fc4087f)) (.fork (leaf 0x1f22e45a839) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xde19c2782f) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x85)) (.fork (leaf 0x1822c456831) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0xee0dc19817) (leaf 0x1f63bc758ab)) (.fork (leaf 0x1a625449883) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xbf57723a)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 50, 82] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 92 [90, 124, 28] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 59] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 4 3 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x19a32c6284d)) (.fork (leaf 0xce19431823) (leaf 0xca58d240))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1ae27c4b817) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1b634c6589b)) (.fork (leaf 0xfa1d432855) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x19222424809)) (.fork (leaf 0x1ea2d452895) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1b635c698c3)) (.fork (leaf 0xf21a432849) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x19224444809) (leaf 0x117e2844e))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1da3ac668cb)) (leaf 0x1101bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10610f) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x12581a))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1f63dc798d3)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x2023846f8d9)) (.fork (leaf 0xfe1ec3585b) (leaf 0x10d613424))) (.fork (.fork (leaf 0xb615429813) (leaf 0xba16c2a853)) (.fork (leaf 0x1722dc4c839) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1ee35c698c7)) (.fork (leaf 0x10a16d) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xd613425843) (leaf 0x2023f47a8dd)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xee0e41b833) (leaf 0x1de3b4758e3)) (.fork (leaf 0x16224446889) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xba56d236)) (leaf 0x1ae31c61847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 29 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(bitC h 30 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 2 (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(bitC h 53 0 4 (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 59] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 2 7 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xea1b432863) (leaf 0xd259d338))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x2023c4778d1)) (.fork (leaf 0x1b627c4d88b) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3b83f0700dd1b43504e05c)) (.fork (leaf 0x10c177) (leaf 0x1328b4))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ea3646a895)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x10c147) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1d62b45588b) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x19a2b44680d) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xb255d2b8)) (leaf 0x1ca334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1e234467891)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1c62cc51883) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1d639c718c3)) (.fork (leaf 0x1021fc3785f) (leaf 0x1358ba))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x17a2d4568a5)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1c23646b859)) (.fork (leaf 0x1e61dc3a873) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xa21342580d) (leaf 0x6604c)) (.fork (leaf 0x16e2d459833) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13d84a))) (.fork (.fork (leaf 0x10115f) (leaf 0xc357f23c)) (leaf 0x1d633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 110 [109, 112, 106, 126, 78, 46] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(prev h 0 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(bitC h 46 0 0 (by decide)),(inc h 5 4 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1b63346588b)) (.fork (leaf 0x10c15f) (leaf 0x11f88e))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x13e2644b893) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x3b03e0700d91a83204c058)) (.fork (leaf 0x1e61ec39863) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x640a813024043084)) (.fork (leaf 0x1e62d459893) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1e234466891)) (.fork (leaf 0x1d21a433865) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1e63ac71863)) (.fork (leaf 0x2022043c841) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1ea3cc5a8b3)) (leaf 0x17a2d45683d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1be3446788f)) (.fork (leaf 0xda1a432825) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x14227c4d897) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1021e43a839) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1aa3144a855)) (.fork (leaf 0x1da1b43584d) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x15a2ac5282d) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1f23a4738c9)) (.fork (leaf 0x19e27c4888f) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xb5563234)) (leaf 0x1ca33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(bitC h 46 0 5 (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(low h 108 [106, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 1 4 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1ba3446684d)) (.fork (leaf 0xe61ac33863) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1da3946686d)) (.fork (leaf 0x1422644a889) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xfe1dc39837) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xde17c27847) (leaf 0xba1540e815)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e635c69853)) (.fork (leaf 0x1d61ec3686b) (leaf 0x1298a2))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1722a452889) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1de3a4738a7)) (.fork (leaf 0x19623445883) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0x1f63cc6d8d3)) (leaf 0x3045f0bc1702c050040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1a233c668c9)) (.fork (leaf 0xd219c23827) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1f63cc698b3)) (.fork (leaf 0x14227c4c821) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1d639c728e3)) (.fork (leaf 0x1f61ec3985b) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x2023e440879)) (.fork (leaf 0x1f22e45a899) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xfe1bc3384f) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x2023c470881)) (.fork (leaf 0x1622b454831) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1de3ac718ab)) (.fork (leaf 0x13625449883) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x11d80a)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1d636c658c3)) (.fork (leaf 0xe619c32863) (leaf 0x120890))) (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1be36c6989b)) (.fork (leaf 0xea1cc32855) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1322240c809)) (.fork (leaf 0x1ea2e45a895) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c05c09006) (leaf 0x1e6354698c3)) (.fork (leaf 0x1d21a433829) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x13224444809) (leaf 0x11762744c))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1ee39c6b8c7)) (leaf 0x17e2dc4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1de33c4784f)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1ea3cc59873)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xb615429843) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1be35c698c7)) (.fork (leaf 0x2d83b03e0700da1a83202c) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x110a1f)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x10a133) (leaf 0x10e1e9)) (.fork (leaf 0x1a224447889) (leaf 0x125e44486))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xb956b236)) (leaf 0x1ce33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [9, 15, 3, 27, 43, 75] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(low h 54 [53, 56, 50, 62, 22, 118] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 4 (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 2 5 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x2c43883906a0c818c21022) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x114a27)) (.fork (leaf 0x1b627c4d893) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x105177) (leaf 0x107607262))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xee19c1b827)) (.fork (leaf 0x1ee2fc5b8b3) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1b235462895)) (.fork (leaf 0x1d61ec3582b) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x107147) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1762b45588b) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1ee39c53867)) (.fork (leaf 0x19a2b44688b) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xb155b2b4)) (leaf 0x1ca324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1c234467891)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x10ca17) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x15629c51883) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1e6394718a3)) (.fork (leaf 0x1021fc3d85f) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xb215422815) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1762ac4d83b) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1c23646b8c9)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x10714b) (leaf 0x5a034)) (.fork (leaf 0x16e2d459893) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1f63ac658ab)) (.fork (leaf 0x1aa2d44a893) (leaf 0x12d653278))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x11e88c)) (leaf 0x19e334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h 49 [50, 53, 57, 33, 17, 113] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(bitC h 58 0 2 (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 91 [89, 95, 123] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(prev h 0 3 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 93 [85, 77, 29] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(bitC h 36 0 3 (by decide)),(filled h 25 (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1d636c678cb)) (.fork (leaf 0x1021842c851) (leaf 0xc758730c))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x106121) (leaf 0x1ba36c6985b)) (.fork (leaf 0xf21d439865) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x12620c09803)) (.fork (leaf 0x1722d4598a5) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ae35469893)) (.fork (leaf 0xf21a433849) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1ca38c628a5)) (.fork (leaf 0x18622c41803) (leaf 0x13683c))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1da394668c5)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1de33c6388f)) (.fork (leaf 0xd219422825) (leaf 0x124898))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1f63d479873)) (.fork (leaf 0x17e27c4d81f) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1be36c6789f)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x133836))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xde19c27847)) (.fork (leaf 0x1722dc5a899) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ee3646b8d3)) (.fork (leaf 0xfa1b43282d) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1622b45288d) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x2642c8390360680cc11012) (leaf 0x1d239464869)) (.fork (leaf 0x11018f) (leaf 0x124e42274))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x11b806)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 2 (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 25 [26, 27, 17, 9, 57, 89] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1da3746684d)) (.fork (leaf 0xe619c31843) (leaf 0xcf597242))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1b22844c889) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xfe1dc33837) (leaf 0x105e04262))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xda19416825)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ea354698c5)) (.fork (leaf 0x1d61bc3584b) (leaf 0xeadce252))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1d22e454889) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1d239c638a7)) (.fork (leaf 0x15626c45883) (leaf 0x138840))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x1de3ac738e3)) (leaf 0x1c631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1a233c66851)) (.fork (leaf 0x1ce19c31827) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1e638c59873)) (.fork (leaf 0x1822844f821) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1e63ac728e3)) (.fork (leaf 0x102a03) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x1be33c4f88f)) (.fork (leaf 0x17a2ec4d83b) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1de1bc2782f) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x87)) (.fork (leaf 0x1622b448831) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1de3ac5586b)) (.fork (leaf 0x16626c49883) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xc05792f0)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 93 [94, 77, 29] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 4 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1a23346288d)) (.fork (leaf 0xd619431843) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x1da3ac5686d)) (.fork (leaf 0x13225c4a889) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1f636c6985b)) (.fork (leaf 0xf21dc39867) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xba1340e80d)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1b635c69893)) (.fork (leaf 0x1d21e434865) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x15229c52889) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x19226444809) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1f63ac6d8cb)) (leaf 0x2023045f8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1f63dc79873)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x2023846e8d1)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x10de14426))) (.fork (.fork (leaf 0xe615429843) (leaf 0x20238440861)) (.fork (leaf 0x1822e45a899) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xfe1bc35867) (leaf 0x12d82a))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1de3b47586b)) (.fork (leaf 0x16228448889) (leaf 0x13b846))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xbc5712e0)) (leaf 0x1ae33c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 21] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 3 4 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1a233c6588f)) (.fork (leaf 0x1ca1d432863) (leaf 0x123816))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x2023c4768d1)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x10f1dd)) (.fork (leaf 0x1021e43b869) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1622b41882d)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1b23544a855)) (.fork (leaf 0xfa1b435865) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1d62ec5588b) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1f23a4738e5)) (.fork (leaf 0x10f18d) (leaf 0x1398c2))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xb355f2bc)) (leaf 0x1aa334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1a233c48851)) (.fork (leaf 0xe21a433865) (leaf 0x12789e))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1f23d4798b5)) (.fork (leaf 0x15a2a4528a3) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1e639c718c3)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1b235c64859)) (.fork (leaf 0xea1cc31833) (leaf 0x12f82e))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x72064)) (.fork (leaf 0x1762d459893) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x10615f) (leaf 0xc3d802fe)) (leaf 0x19e3346584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(bitC h 45 1 1 (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 0 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(bitC h 46 0 2 (by decide)),(prev h 5 5 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa62216caf5028a138c18842db85c60b6a10ac8df042a2392215caa50e7910a60a2847288231b8c37483ce881f0ac434186b50cf910361218b430479101e20387a68817066c57a4409957a2a045158adc880f1d7c3ae83fa88071e0c3c28b0a880321745ca886087ff2a1c544838487fb25fc4c0828887f721b443382a087f3158c0e5817b04710f8e40a8a3310b10f7e2dc886d10710f6657e88e5155e105c28643cf91de0f3a1ebc92f12522c2a1e9c3d507760d961b18365050d0f3e47982a085b70b6c14343c78a5214ac3a143c381da03bc14c43a79116223c14443a586b60d5c14343a395e20f841d0c085018d0c8616e832087030d841af828686ff3dbc7bf4319863237221b9c3191b8d0dc618c8dc486df0c646e1436986323702161c2c319b90d561618cda86a70b0c66c43518586335a1a7c2c319a90b5616a8cce86970b54666434985aa332a1a3c2d519910d1616a8cc685c30b84658434385c232ba1a0c2e119590cf61708caa866f0b84654430b8616315a19ac30b18a90cce1858c52865f0c2c62842cf859e30e2173c2e718510ca61738c2685ef0bdc60d42cb85ee3062163cc0b058e0b2c5fe4327858e2fe2157caed055d04b6574812c807f2ba401f4321879a0eea18dcaff0f8227044cd43199b7a00046df431599661a4465a43138e961d343a78751054222144438b0a8623065c57a430f810a01fa186c983130a0a2217dcac913f90b8665282b1194d0b566618cc5028f051c57a42cd99662cc465a42c999be3384162c17715e90b0e66882b919a5002e62d800b05fe0c2c64682c31892315c633800b191e31b463b42c398fe30fc5958c4080170c34187830b18b20bfc62582fb187a0b9c61782e1058a0b2416682d50586002c7be8f7b177d002e0058bcc85870b0c5ed42d585aa2f92166c2cd17e50b261648c02858b0b1460942e185c23082187cc5b18d50c366368c7a858f0b1c5f382a517d10b1e1638bea8617313415a8c4e85ff0b3c17d8c3a859f0bfc18582cf05960b1c6068c0f180e2fec5fe8bf717d604745f4430b85ee307217fc2e718550bee17d82f705c2307a17dc2e718590bde60a8003182d0b9e61182ad18490b8616282cf18210b1616482c518010b2616682c917e10b3616a82cd17c50b5616a82e11ef63de45de42e180162f2a16ac2c317b10b3e16282cb17fd0b1616482c517dd0b2616682c917c10b3616682cf1ef23ddc5dd42cf80162f22166c2c317ad0b2e16282c717d90b1616482c517bd0b2616482cb1eee3dd45dc42cb80162f1a164c2c317a90b1e1628bdd058e0b247b98f7117690b260058bc2858f0b0c5e842c5858a0b1c7ba8f73176d0b1e0058bc4858b2f4c161caed179d002e5748bc0801300245b5800a858300245b4800a857f00245b3800a857b00245b2800a857700245af800a800f00245a4800a800b001458d80068573001458c8006856b001458b80068007001458a8006800300045898002856300045888002855b00045878002854b0004586800285432bbc5758b0685332bb45748b0485132bac5778b02850f2ba45768b00850b2b8c005428395be002a140cad9001509fe55b800a84f72ad400542799566002a13bca41001509c651f800a84cb28ec00542639472002a12dc961001509564af800a848f257400542418fe6001a110c7f1000d086e3f7800684331fb400342178fce001a10ac7e5000d084e3f1800684231f84003420f8f66000a106c7af0005082e3d6800284131e8c00542078f42002a102c6af000d080e356800684031aac00341ff8d52001a0fec6a7000d07ee352800683f31a8c00341e18d42001a0efc69f000d076e33d800283b319e400141d78cee000a0e9c6750005071e3398002838b18c400341b98c56001a0c8c629000d063e312800682d3187c003415b8bda000a0acc5eb0005055e2f4800282ab178c00341538bbe001a0a8c5dd000d053e2ed8006829b175c003414b8baa001a0a4c5d3000d050e2e88006827316bc00141378b56000a097c5a90005047e2d28002823b168c001411b800e16840024119800e167c0024117800e16740024115800e166c0024113800e16640024111800e165c002410f80061654000410d8006164c000410b8006164400041098006163c00041078006163400041058006162c00040ff8012162400540dd8012161c00540c58af2002205dc549001102e62a28008816f14fc00440b58a7a0022059c40f001102c62048008815f0b3c00240ad85920012055c2c7000902a61618004814f0b0400240a5857a0012051c289000102861438000813f0a04000409d84fe000204dc159000902660aa8004812f054c002409582a20012043c14f000901f60a5800480f705240024079823e000203bc11b000101d608c800080e30454000406f816e0012036c0b3000901ae056800480d302a40024067814e0012032c07d0001018e03c800080c301dc000405f80e2001202ec06d0009016e034800480b3019c002404180ca001201ec063000900ae03080048053017c002402780560002012c0290001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x24c03f45e9950a17a233dc1bf04c215a40bd82448af32bfc24285788517000414a8419051519e64a489550781128e158816f02820482004c009094519de02e803d01d508ee11d8b3d047d19d657b872716e21c920aec2b9090a04ec0d2812902b9141e28380e8842b085457e445388a62bfa339c72315ed19c63908af68cdf1c9c57b466d800e1e9a335c0010f690af615e8a428cd3266457f42bf857e2ae22bac2c10ae9032e0658af08c670ad4319466791ce2bf2330c8e115f9197e4748afc8cbb000414542bb8576259222cc45915fd196e158812088270aec209465985721ac232bc2ad00fd033e0678af0818f031c57840c981922bc2066c0cd15e100b6152802c833b067457a465388c22bfa22bc45715fd117622e8afe88b7116c57f445f88be2bfa328c2b902b913de15e84f68333066457a4073800601ca326c2b10cf909f6003827c8c97267457f4649933e2bfa323c2c115b919164728afc8c87237c57e45f380122b922bfc71f15ed123e4ca8afe89130ab42f94341801215fa199c489091e2c2217bc34105ee326c6498c9115e203d217bc33318da31c462d82f68c630984122462f9d061524742455d83620662210c421050d1136004855d0afd017e02f8041089918b65028b9b13f9174e2e98c0889a7134c7a1462b89a63d02199c333191116fe2df8c34832f065c621462995ee17ec313caf70e9e1c8a19fce33067e38d2312cd650ea6359a311caf70e9a1a24393462195ee1d3439381df0e89187e57b8b0b0bda1d44391461d9d0623d4742461b874a0f441e0460b9b4609b46d046059ae635946b38b448c0738cc4378e348c03031c57845ff828a11ea2fec29f070917e650a859a8be3218420084790fbe2bf22d3c3fb0b4e0a822f7c5650489067e0cf8af48bdb2a0453f8b0a8bd717e457883d1018d17a657f8a89053e11622f3c3bf16a60ee2249c493161629fc53b45e591e223b4585429b95fe0a6c241845c8bc717f42f0caf1019e2c7c06545df95fe0a7c28b84588bbb186421545db901217662db88348baf1ad435d82888bab07340e582868b671af435f828885ff0a942d942e18ff6284c41e42d595ee1c9c5be8722859f2bf423d847301521f7c15742cd8d2e1d343a042c3912a2244144400b859a175416182d505ce3304170800b18b60b3c6318c6d18e9002e63682ff18ee322c0058ca28bab0b2467542cd99fa33ec2ea82cd19d917561738cbd06960d541a1c2c919d10b9e1a185d50666322c17382ff18f117566508333190e31fc64f8c93165a3242199c2e718da31d217bc2c718bd0b9e16382cf18c90b1e19985d50bae0b9c17b85d3058d175e2df8c368bab065c62245d3980a015c60345d19b5e001c6d845cf9bda00146f745cd9bf61ffc6fe45cb9d660fd475a45c19e2a287478b44d389a63cfc2c48f3c89a7134c57f43359ebe0b047b0430b9ece00247b442ff859e31a4185819705fe3122167c3350b8216fc16745c1832e311a2dfcc311866022c57845bd95fa377c3ef8de08b632bdc54285af8d1e1c7a2d6c13b034a067a2d5caf503520124205419b888e29c20cbcc3f0886310203ecaf5032e01f40cd45a9950a1be453c45a78f7e20f2108c837107a16e410882a08b4b24dc49a8b0a8b471d3c3a683fa8b3f000416c859e8b2b216443185c70b2a0a844398b0a8b2b21c42ca45a1945e283c501459f852a0a2a2cecaf70d1e2bdc54287870e49166e5028b9d13fd16663928af68b2f1a3c39244999df2126477d459590ee0a822c9ca15140516463fd8a131405163e38e8af68b1b2a844bc8a708b1725c44b982888b132a4c57b45878fba23a22c2c80d10260a2202bc05715e9160e57f841908b616062418485053115f611d8245168e1dea20ec517083a14322bdc99715fd090657e88e90482237a151c51d0546264c22d45798252114a2bbcaff090a04a422f457384ce0584206456f88fa2cd423b455181d60a8400283c28a9f1bb43748b0a8a9b1bac3788b0a888f22ac223454b90020a222a4c90511fe0a822a3c803130627fa2a2c6150619150e599819c88e328cc238454188ce29c2017c02f15e114fe4718afc8a7b25f44bd82888a77346469745398c1a1d0a29bc8e916ea239a249ca970925127e24f8b0883432bd40d08b35081511a60eb84688a5b099c075452b9e520af47954527968208ea120c18f0481148612f846c89e72bf43ee8aa109e5144e13780ea8a0f2ca40724501877a2d6c1dc44ff9cae39a227ecebf05763b02107cf49041d13e613380e4856f13c415b44c7898e3d4a107c4c71ea1074e10781d289eb0a8c3e38afe83f71b6c0fd86d889e7119c46f44db8f9e239a26cc389169a0e2a26bca031766280226acef9090e3bea269cf3d0a3a3cfa265c9011615131e7a682bf1e9d12960ef81e10dad11c650d87fb08e1119e452846689472b0c57244a195fa22742158aa5042a1d0c0fc82a089272a7c585448d8e1a1c2c14441f1828e07c421e4471959a25e4503446d838608e2234c1c70db1119e45182888343068457a445590d221ac58541d383a60a22229c45d169a117a228cafd11ce2e94470424184820a82226c14509c6068a225c85b17322162223c8a9051111163fd8a008887187457e443d8e1210aa21dc2bf073a153a21ac2a107f61f3c430443395fe116423080990906) (ReplayFast.packedGroup 6 0x2dec36d484b9dc23bc478048438fba28cc4314833870a0e34044882f87320a62414cf1f09da3c82413c6ad0b96131c3578343041e0d52410c47f161115ce1258572903f1f543dd89710cd520763a782a08fb718443e486890e9a1ed43a2824f0d26078420681730fb5206e1348b08902b0bac17285d490270efc5aa83ba8feb1bbc36b47f38dae1b7412782c508191fc62dc8a1b0fdf20dc5c688388fdb009c3edc2c50fb51fae30883fb054210d43e7805710c628cc57a826709da101c09d807d0332009c04d85d50fd3027c23c47e7815e15ba3d7c7af0fcb1d3c3a142e187f60a843e082e08fc717ec46447e1804e0b1450d87db8baa1b7400085b705111f3623f84dd08f51f2e3a786110e851f2657e83cf05421f3c32f47c787a20efa324c57b03fe19223e1c5b9106e1ede0aa86da8f6b1a2433a874c8f67284c3d8c7c502a320d40a8883c8f5f08543a1874d05411eb630a84888f57092412b840c8f5315fc0c885988f4f28bc5058a068f4b1a5c3a247a383861622138c26504e228023d0c6b70d660a223cfc5b705fd1e7620d8419050d1e6e15083fb0fa2218a3cccaff0c92192c3e0868d0541086632582190af51e5e34686708f271eec335478b8efe1ae43bd47478c1a1d3c3a38b7f0e851e0628e851714ed04860df81208ed727044e182a08ed3022c578454395ea150c20544218d722854504441f883e10823b3c2930cb91d96018816300591d8e14b865c827f04fc32d4431886210bc1434761834a06a414c475d8d72286c2cd4757884a1d5628b850c8bfb14745428aff074a0f342fe458984be092c0b082448a3b162428e8afe8bf31ae42fc4749806605e4016473b85de0bc4143473992ea25dc14447378df22bda39ac97508131f5433542c192620b043c28408819f2bc40678b2701911aae04480ca8d533b6c77746a79db63baa1b7cecf1d560dba352ce871d311a8e72e8e788d433974739469f9c72393a194c3291c451a767078e228ba3383c71445cd8ba2173234dcd6b1afd1a566b58d848d1710146aa460b9a7e35522e0cd3f1ab50d3e1a78d2e85930b2468545bd99e2342a2b8c2c91a0914d66788d0486d30d1c3558e88868f0d1c3548e74868f0d1c3538e5e868f0d1c3528e50868f0d1c3518e3a868f0ca43058e24865314d4194834706d2374a29ac5bd1c210ca629583290d42365a295c52b0d3e3602295c4f10d3a35b2278c4050d36355a202c4050d2a3502202c34f0d1634c21a7c345069e346a1a2c2c9068a341a187c2ad00260e0418742c9866e0b24679407f855a02140e0807e83e3110c13681f086ff1e14160893714562a3c56e42f9880a0be2098c4f10261010e2788042859715c429a42b38ae20aca163c2c719060b2c2e08c98866f0b1c19b837f1909134e29584d28d6314ac35846ad8d5a1ac2398cef51e0d1c9e77b8f048e4b3bd478247239daa3b9a390ced51dc91c7e75183728e3b3a0474a470f9cfe3a52386ce811d251c0e73f8e928dff395c73546fd9c5e3912378ce311c891b567188e468da70d4c70d45cf8b9e386a18ccd8b06311b466c683188d97358c6bb46c99ac235da363cd631af11b1669b8d4a8017002c69346c380163492163c6c3058e3182361cc5d18e50c2e7ab830a86ab3d54185434b9eae3d6a1a1cf551eb50b9e1738d0e864f0b9c686400b85ce002c68842f7864e33d2173c6c306860d541a582f705ce32fa361c32719f11b061938cf686173d6418544c79e96131a269cf3b09a51ac679c84d28c573cdc31546af9e6a18aa295cf130a551ab6788852a8ba73c3c2e945cb9e1a174a2dfcf0b0b7d0dce758837286e33abc1b844fd9d5a13f42e58eb889fb13f476246ab9ce21aa672d86a79c9a1a9671b86a39c42182e2de8e0c86a7376c1a945cf9bba0d4a1a8cdd906a10d266ea83488b9b37441a345bd86d217342e78dcf0b7a378a2e7c5cf1be117362e68dfe8633367c18c433d9b3a0cf2197cd99065d17466ca832886d31a841b485d11b26182c6d245d18ba236ca350cd7d0d3f35a434ecd530d3734f434acd2d0d17345c1a7cd03068b0b246774337992e0b2a164c5c105920d3c1a28cb7192a0cda164c2c919c51706640837f98ba31ba0cbcbf7032d0cd65fa819686170dfc18583351ec90c2e1858f6c86ff0dfc2e083351ec517061858f6a8a5714ac79385c11e3914ae2958f308ba7174c79285c11e35174e2958f2e8b7f16fc79185c11e3116fe2958f2c86e70dcc2e58ebc86e713f4764437186e2172c75d437189fa3b1a1b7c36f0b963ada1b7c4fd1d850d4e1a9836f0b7a37aa1b7c5cf1bf10d4e2e68e0686a30d441a985bd1bd10d4e2e78df686a31734702434986920d442de8de686a3173c6fa43498b9a380a1a3c347069216f46f243498b9e37ca1a3c5cd1c010c6618c83470c1636b21a3c5d11b750cf61b9833d0c1636aa19ec5d11b710cbe1b8832f0c1636a2197c5d11b6d0ca61b783290c16369a194c5d11b690c9e193835305ee32ec1a443278592339a165c2cb06a20d1c19e8cb885970b246724197865e065c2df832905960c9c2e9468592ee1a1c382864c8aa3255457e44078c32110c3088550800f001c2034121856205c409f81208d03000440587d70f69111650d844488c32a1457f8a89053e11821fac3f512160efa33fc2b108360494090467d855a))) (q (ReplayFast.packedGroup 6 0x147c2ae829f05be0b641c280850ed20a1c2bf81270945157628b824b14362bdc1278af50aa21884276855d0006053c1ef86910d1e13d4442455d95ee2bd457e85510f5e184421a83eb04ce015c46b840702761572310c62111a5245e57f8a15122107a657e81e892232bdc57f896f0b3a1a3c3a78219029e0a8230ac6150511243629885290fb511de23b8b4f08f51ede2dc87b70fe1242e57b824f11961a2410086de92131a2437386de920f23cc307864491eb294c52789fe91d70d0c1aa48e99a76350a471c86d0fe121fe133823c909b260c3f0475b9aca1d6c6b341f98e8607e439e4009946a0022419ca1b13fd1fa657b86890f0616623f0c7b90cd50f9e2768af484d70964135882083cf121c15e412b800e0f44409407785d60b941434007800e0f5444983bf07760b7c16c8af707aa2bf455287db150e14745428aff053e0fcc1f58833070a0e3426484cd00c20a1c038807708b602ec4268b08800f2bf4003812b15ee07040df8b41038621b40018af50b72286c1ef883709ea0f9c1dd83f50fc228cc47181e70a6213b43ed887f150a0ffc0b98aff01120a1c2c087e88fc321b457a8af71682070c001885d10c6171c02b87dd0fbe051455287db150a1f841ff8aff047a022405f858101d607ac23b412b82562bd2473c1bf03820a1a426c8d704b208f2419c5e9150e1474038838500c20a1a3f3c85d1726217a095c00702562bf455280070006072c0e685030a0a213457b84a507a20eec3108a3304ce238409d8a1b07be13d41c683851066022432f82990fbe1f9a095caf715fa2a943ed886d00062a1c28e8a8515022bfc3e383d10aa21fac5178a3509da099c4738afd154a1f6c43680030286052c2e285c700ae213c32f86430886185c296830d01da29c42c089dd13d620e427a82a3106604ac09486dc91cf21843ea88910b72286c1ef883709ea091c1ff86170112175c2c085f10546051c34887450e22053a46fc5c710b92246125816104791fae552886d10ba218c3f0814302961f54133823d049e092c50d86d70db61c542eb86170e851886436885d0286099c2b98a1b07be13d444844a590da1fc2215caf70e9a232a003caf5000e07bc003850515fa2a943ed81df09da1fac57e8aa50856129430b816102de05cc10f817714362bdc3a686890e8a0f4434981e10dba16ec2db80c70512018431047eb8fd62bda467cee909aa1c947788f01104d21fe5428aff033e0c44012803d050e0a5c04f83ff10fe11e243dcdcb09ea37323f6c87b15f91fae57e8aa5150e14745428aff0f8e0f442a887af0c220a8421a87cf00ae099c32f84070a9201f41c4838d02de05cc030879b852e0a1a310c001050d077e57e87e1094a2bdc57e8aa503bd129655282b904ce08f457b824f04962a143a6862115fe1d140458a1b07a212941ff85bb053a0f0c066443b9d4e0f9c75441e98c2219140e2874283bf234c2a887c6800f1f1c2a8879b15fa2a943ed81df168207740f481ed037e07041e883bb0fd62bf455287db15ee29fc5408551087625e43ee858d14660f8c34b864310c626ec56187e100ae186422a8203047a14b412780f5000d10ee57b8a8515fe147457e8aa50aa21f341f983eb0876235c11e81730fc20a1c27688de8fd71fac3ee8a33119e190a3f5caf707a20eec5428aff0a3a2bf4552855108761fac276847308f61f7c04f84850c860a1c01284068fd72bdc5428aff0f9a2bf4552855110ee1f84308823d0c861f7c23984e911ae0faa0efc79b15fa2a943ed855107a2077c5438af683bf239c2a883f307d62bdc57e82b9154a2a143a687a515fe1d140a381e103be1f343f587a515fa093c12682490c422c24045848109b211dc1ce87ec8fd7099c11e816102ee1f842768a1b08f61b7424187ea91cf2bdc57e8aa50f5e2a14469861115fe28cc21a805704ce13b4203813b090a11ea410c4811041239632f818f0c85238e519814511c313b4239809f050e009c012831091bf027c23948d7849a0924584443b95fa120423b843b0fd9235632f87f38c8a1f3c30882a08fdb1f7c32f47eb878616ec064442b8fd610aa2eecaa50c3217743f5c1f90e851f860ba8177088a286c5258a028fb729dc5d98a748f372bd457e81c3154a2bdc3e385510fb61ebc51987a50c221e6a3edcafd03862a9457b85510f5e185c1f983eb04ce15cc50d87e115fa070c57b87af0ae6099c30b87da8fc30f441dd87eb0e9a1a243a2869303c21fb43f9840d0b6e093c126859d0512188457f87d501161f8432f839d09b1234e57e87af119f184443b48c38e96230a3dfc2a10b4e1efc41dcb6d10751f860a3869303c21f343f08b088f4b1d343d24597849e165c57b48cd8116031a465caf7049e1a242cc48c78c9a0a220ffc1ff0b311f863d581610fc1231613380e291871d4458548c19cf63a3a040c0810cad22d67478e9e9167185c14448b188fe2c241f548a984ce22660ba82388ecb014c3b2489387aa0eec16f82d90ba921362a887c684ff21343f942478c8a1d0c123827f0e962c2a448c00310ba052c3f9868f0d222bfc28b8885870a116c43fc0890b010a061408b0a90fb2bf43e7865f0436218a43dc87310f30f3c322487787f60a8443ac7cf10c521ce57e8b750c221f22438c3d10775053e36c814f0dbd216e5078a191615215e2eb89fe909b) (q (ReplayFast.packedGroup 6 0x221457f4a2b87c20e32514c78f0e79012e02585068117022c5784a278e022a1c53e49f793ee2bd2511c0490531287e00182a08fb31f643354a17950a29f2506caf5033a2c840cf4a0b943628222c3c9490b0d2816499892d070927e613687448b6316c457b49f7809227ce13783108b631c042d8406981ca01a407149e39c7a180a10dc3d106ba204a0a8c83d02a2086c15049dd8c6e1eb24ecc53115fa227453b47eb8ad21faa4ebca8507fe0a7c57f49d581e203cc58449d38d1e285436c49919dd21c9435684c7104e3bc478085cb0d5e083c5668990866f0cdc4b149d1874a21c24cdc6390d6e264e2e4879e919f2bd409d81a5033920a627a899b0cd5209e41488ce8e3f20a4413443b88761c7a1b7c99308760dba2dfc8290b7d13f621d84fc8d830c5436045cd90f617321a4c87b06910d4643d83508da721ec3694327862a0c9a17bc31505ed0b260cb831505910b9e18a82e68653065c18a887b06511a2e18a81970d1513c618a819709e10d1e0cb887b062a0d1a2b8c197062a15c2295c315032e14aa1a7c315032e0d3a1a2c315032e0d1219bc315032e0cda163c315032e0b1a202c315032e10146ad46c580161b12356c8290d59134e41484d28d6320a435845d39052174a2e5c8290b951c8e4c987228e43264c390437188760dc21b9c43b1d4a0dca4e4c9931da1137e4c98ed284e714bc26f83f304e6156c1a049c795fe0a642c0829d08b527160b78173050d270e57883d500b105ee0bd817d050d270625c8f08937f033458e80ca8fc31f5c3f049bd89c6050418849b981560a624dbc2d905be0a1a4dac709154a29c24d9c6110a7d26c61e884d8935f15a4190433b832e0c54680834e86730ce419d8b08935b20444d5c949124d241e4838afc8b87170c2da82fe934f2bd412f89a5828a067a19fc33f1c4e382470949a38dd6344a4cfc4c70d5e083c4c8499d8e7e2e1439e499b8fee1ff414446fb8df62bda42bca1b10ad18363a7860d0e8126663fd8a02932f284c50349818efe2bda361c55112921402005c3150d86265c67f89951302002a4cbc327001526562528cec93273b2c4c38ecc862b0c5457b482990522bd221dc43b15e126467ae830a93030bdc17346138c6e184c244497d84ce22424acc06900ce032a0b5c16b12b125de0b684e1097500c6578824b0062031a4bac24f066a15fa276c4ed09c628024b4c17502ee27fa4b2c4ed09c6281a4b1cc9301ea32424b0caf70bea189a4afc3d10789257631b863b051114f6144853d0d32103a4adc0c3017e0e124acc051128d2556564896f14f9253e44e892892970a242eb8683029d251e018802c92771a0c36c479995fe0a843cc87c1044220f2494caa50fb51f9630687e4808f00bc023802c921b138c25d479795ee1d343cb468d95ee1d34346859891c30a5c458467395ea014c57a84eb028a05cc18841fd8afe07f433948b185561972109c21b042614fa44cc0af073e0a6241dc75311a51fae125816d047901d618880750e751efe1fd87be8ed32a8c3d245cf907620f229cc5290a190bd6049807e856712f458442af84be2262095c3eb11ad001e1e883bf0776204c458893b0256001c57a8af7049209342a8825f047205bc0ba80270b9e28cc27681450ed2147454382af0a5e14c4159809d013e0e3429c847885670a1c03f80850886136432180b1109e210441085f0855f2a1c51984ed15fa2384239847b002a02143ef80a9055e17f415982f505e51da64868afd154a1d543ed45cf84be08e4162817509ae286a003c00715e9002654e8008831f190c43e865f031e0a8229cc0b11041091e57e8aa503d3186432141df85620a22003c93b15ee18946a7812b04960c546768d39049e364445883d11026387c1df855107763a9c0cb8ecb1a563a5c6bd800703be28cc5178d010ed234d46a38d5d1ae6361c19e81e905be0b6414f83ff010a0a1c0b7823904cd07a65438e59150a3b6457e8aa503d200247a38a811cda35ec6a78d2b062a0bdc173800b0d8a189436483191c9638243018a1b10f6173c37e835109fe385c7158e411caa399473d871d0e3e1c843f585dd0c3214e4321824704211fae41482f71a12316c6bd8c7f1152099c1638f09047214d41628d1f11ea34cc7998d43119e35647708d6f1da6360c1b8832f1d3e0d247488e131cee389c4948e6083bf2bdc1df855110262bf43f581de92831354780493f85be0b64473493d8a0a15ba49dc12b04762bd2497ceed1df906ee68981bb1a2924a671e8e528eb335943ac8d66923f340429a491d95ee1d3c2fd88d292372bdc3c1874b0ce9246628d8574922320842b748d395ee19c45bd86728a730fec2d18538858f31b416348b195fe25bc09588b1049e092c19a8af7150a28542ce87a90432192c10282a1029e0b1457a823904be001a458c12b04762bd2442ca8515ed1ebe2dd80c68ed334041938af51a42348c2528d0919da0bda19ac68f15ed065e19a85bb032d1b9e2dd83fb0fdd188668986e71a29157677c89d11df501660658059018d129668981ad1a29001e1e88813077e0eec0038af5094a05dc11c8266894b2bd411d842b0496286c1278afd154a1f6c2ae823b0856092c50d8af7049209341278afd154a1f6c2a887ed094a053c18083030d221a3c22c845d15fe143c45883f28abb244428b850d0a4a) (ReplayFast.packedGroup 6 0x2c7602a88c496372b3c58cc89d14e12c5e4b9842491d335cc302862511d127e611e852713f1169e1fd85a70b721fba4c5ca1d1316261c22c48ef9a261bbc68a48bb95fa1f3c47785368407053c10186de916f22ec45b848e962b1b845b686de8d231a4457b4b13920e1f22588c00505412c3e043847c813302643294b0d8f0e1b6a583c1770a412c160488a669607120c1e14b018e0a1c1c1444afb92aa2bfa326c6990c992be6275842895e7229c5384aef8a3a145c53c442d95ea097c0ba842c95db2a44549405187e2014401680c101c92bae6c887871b1d0b9e1738d011a1115fe57b8a850afd231e39c88c695d31584573c35910e114062b4850095cb0294053838a95c702bc056838a815724b44998a3701560e121d0caf107420a1a570c2a70cb9274e3bf89d2885314a4214466995fe19a45c7864a95bf2bd40b2831095bb18d431c828895b706ac0d38b0895b32bf43218ba10cc1248e49187ff07752b5e5038b8113f92b562b4817504892b4e57b8a870df2234a566c02b00ba0662563c5d50846196a560cf011cf63bc4747837d14892af612585278a4e08f255cc3f100ee14020fec1fd0541251e136825f0e8523e67458e8d0c3a39bc35044cb91f2132a3efc7df15f924ee3ee8afc914f229c57e46cb9dfa174a363c6cb0d8e35946b38d5d168a353a3dacaf7150a1ea2391c6350c720c32390c947054a00b414485bb1275137e3da8af6887710ec26f437386e6137a1a4c3730e410cbe1978348864f0c9c69042e785ce348a26fc4df0e452ade26f8ee286a713f47438e9c86a30d4443d83531c392ad61a88e1893930d4470b44fd89fa27221b8cea106e12abe57e8aae8f0f1e1c57b4ab3947a08f41334a99821e260c41449dd95e203bc066490b8496242a2feca870bf9238644485f713b90b96172835711c127664468a98910b147444243358a522762127c24b049e0cd436f47e18fee1f824dec171137929be125824f066a1b62449c41911c12136401884c903f2d0c44947a39006207a3a4c5650f451cd6451873485c70b8c3a445ff8a5217fa187c00d061d14f6087853c885f013c537435f885e0d7a4a8c89f13b9182637b85f50c121222004c95100111dce37d82c50ee608e24d1c9a31a2916f636085bc951b09b43c7840c8d571aac57843758122039a08fc11f15fa2bdc2b28ab086db1bdc546411f823e2bf41ba836d14ed206613682611339205e40c881705112a9e5508a7a94ef15444a483be944f13342648b0894072a9453b46e78e0229ca29bc53715f90df674f837086f305cc0adc0530059047e08f880f06da0e7c1ba811f0ffe056c2b283ba82b71ffc57e888d154a2aa430b83bb0b0a15b4385898514e1047e57e837906ea0df41cf839300da01ac037836d056a056c08f86fb14061b9c037806d06ea26fa373ca2717022bdc5588af10196093c44980cd0f6a1b9a513cafd15ee2bc4065824f019a16ec51388931561289e50d8a550fdd280e57e8b4315622bda08fcafd056a0db4037806b00da0e4c1cf837d06ea0de40ad888d154a2aa432f86170c32047c2b28ab115ed047e57e83bb077e0fcc55c8afd0faa195c5018bb3061a2ad40758057144e16cc559896f15fe0c344c3811f15e22a9c57b4ab3956e0bfa513c2390972289c4db816f15e9289e35d844514362aca501cafd0faa2a94446865715ea099c5018af511522b2c5138af69407280c5658a2715ed280e11d823902de26dc42b8a1b149e29ac55e82c51082280a55ec7f10f9210ac5784ab995622bda55bc5bb01992ad61338af4956716dc42087ee9563223454389298df224a2554cafd111a2a943224917911a2aa2212c6870c99056e5788425019a2bdc57e888902b62bdc5438ac90b762bf4444863b027226fc0658a990df2093c124824d12de261c2158917153a208413583f301cd056e558815b0c8a2a92558cac915fa22241868a988c8f2afc547864695530c3454c4aa7937e032c1278249049a175c4108a9d88b6194c3488a1d0db114e60e1853895332a1c54bc6f914552a5629e8288884b24b457e88891592249a211c423084a0a1a3abc7550eae108c143458f95ee163c2bf4a9395ee1e1c347858f12e9292e5258afe951b17dc3ac4a8987e20f12277caf500aa13bc20581bd036e2c2229ec10b020e1bd429e40e981ce2c840744a8388761c82537c163128d299e0738b2301d529967458a6393923a6c27e4a619a26153468a4a5d9a2606f468a4a5b80aa13e252cc78f0ef5080e10182a094af3a0c1cf8e84916b39ec45a837094ab07ec1fd46a59c662d6471a436f8d4a0dba450c8a115f9152e403854a94872bd40ba8a4290eb252443a413d890a04f423b49bf937e2bc2525c68f142a15ea2c7cb850b1d040e41080fd02061602523cd4f0c4a35646b7433795e231b419b484b89be212a2d6c5ad15e902a623980a908f522c657b874d11a51d6e44d889f05111d6644f861709110d7e1af829305a222c2199c0f101e60ccc1e142b3897e0aca302cd750c0a353c6ac449f8eb21d6c15044999df23bec24c849e910b2a1c4424a4589be3b82521c4e5062129062718472947f138c23d4a3d8c8218fc1444a3b853a0e1a51cc4430c8528de499892d0711049e57b81270efe15fa518c9490c8528b63848a2b954a29f21c3c38d164e0e1a442ca2b053e)))) (q (q (ReplayFast.packedGroup 6 0x1a2c3128b54906b1f1441a469d9c3e180c34e4c0d87aa0eea605c00510390f2e1e583eb077d30261978c079a86291a1a5c6190c890c2e1a5830a980b20145688a00980719145c9853e9803110c0744bff8baa2f025fec5d515a92fee17183d297f31a5431243719d160dc25fbc16d15792fd655a8e2a8cfb3a341b841c9839219f2591c25316451f8e47987e297e7080415047978de6207433a46018b822f1a1aac68d0f2e1e1c045860086870d0c1aa4bf1948e0cba5f7cb9313652fb62fd86110c652a664b88a989783092c0b08bc097d70b1c29a4be99c562f9e7208b8a97cb39b435043cd86b20f341dd46a79dbe3bb478185cb09a60d0c35383548bdf17542f74b65901a2d92353c20f0b7e3bf477f84d51dae1a9a24ec7d509392e8e3f381430fdd2e663ef856e8577169415d4b81955617ca2e8c5d10c062e82563c2511041199e479866688131af420485b292ab2a944aa405185d60142368c01700262b1a251c1cb0026128a1a8c6d106a10c6618c83508da71b4436944c786321b4a1a5c4c706950d0e26383428dff2e0437f4b8d9702399a5c5cb811cc90c9e1938b8a85cf0b9c5c5433d9b120cf25c2cd1f17092a765978a9c96cf28cc5cc4a9991162d9a4dec10d153120a6086810f1051266e20a816509862432179c7ff05e5073e37d81ce886f261c21b4895912a2e8a4b6c96d17190b9620c82e48ffb1ff44cd484d937a2bd224ec897109904b6348812c8937126c24e83c297c70d645a04be1925a26aa073c9d501cd012e077804a97bf1a645144bdd86b20f444094a298c3228a25edc3c301c9058e3f3884300ae1544071403585be058c01a4bd98de61dea5ebcd6f0d292f567368e7697a71d7c1504bd19292210a2c2c7dd0b092f3e1e883a510250ee62b281cb102a0d941dc453b8a761702475c5cb0b7e23aa5e6c81d0e812f2e00181fc979329144134bc78c4a35ba0e2c1c511912f1614d829897631c0c73d8bb0978720743a14b2f95fe194c597845a9783099c1224b5b82be2d6a3a3c45510b91a6e3a387a50541173634d85cc977f1f7c2cf4bbd84de038a5ddc061018d2ee6568880f13f92ede02480e4973b2adc778469b97061a6a5c6c6f51739278e5c689e2976b389c5d041018202040a0b5c2eb02d52ec67478a8306fa29144c84ba99b0e0cf25d3cd1d170927f65008bab13f92e8e2fb8612974338f45c646138dee184a4cbc7fb132d2e7e29d8d44970714ec305462b8b7e083e315820e865f360c197452b8a5617322c8c9670b21265e4b38b9f14662e0c4cb4b9f946616425cec69908490b8e02782e297372b7414485c905fd2e664bc8acb0d72282a5cbc6890ce92a2e4968805124d1a7e5478a8b16151a7634e869e8f731ee43ec4b7d8dea1bdc14445858b0a2df22d7caf7152216ba5cacd650ea6359a370c6910dc12e4634886d894171fec5054b1395fa254c58949b395fa23cc4d94b8f84da08e25b7caf715221a3c2c747bd8df22bda1e4c3eb07920ef2204c5850811055e0ab828888131ef44b8840896cf1ef420446cb8e4a291436548eb89a618ac475495794261fec50445f392ae17ca365cef11dba3c0477686cb133d2d963de873496b30ad41504aeb8df22a8c3ed4045805e0112194c3290d3d217e42f8b6f10c523ae263820f11d51abe357820e832f2d945ac8c5b032d26465b3899086772d6462d833a904f2d9c413471f96ce1c7a34fcb650d3d1bfe5b286fe89ff2d9427f42c998b60b22194cc5b16b20ca2345cc5b16b21a2a278cc5b16b213c21a3cb6516b2316c57583468ae3316c2b8452b98b62d64295434f98b62d641a742c798b60b1a29dcb590a7510165ac8c5b08091b165ac86c480172d640058d371a99131e5b384c6841f2d9c1074b8d96ca394a5c5cb591a692e165ac8d3297032d9472a4b7f8b6628225bec9530b9221625bdc0570fcd0116022802c96ef0fc41dc481d8e9a207232dc1250cb500d601a8b24826b04d432d499f96ce1ac44cf4b7591ce16225b9caf500ae26f25b8ca150d7227fa5b6cb5918b615c429d8995069d1a5634a832e8dcf2a143734b6b80ae0c425b4ca1312de27fa594c78f0de61e2a16dc2db165100ae015805d03411a963528e1e96cf3d145578f4696cb39241ae8e4a8c0b357c3024b5f87e620825aecacb12f229e20ffc20503fd2d6e092813e96b334a437d8d2a96af2914778480b901620441444b558d3617325a9caff053e145c32947d18fa2217a22bc29f08ad2d461e08b57077d2d3e2b482ae969b0fc41de4b4987e20f021a2cc5b18fe258c1a24b478aca21c25a2cafd0a7e2e8c330466b85121d6c335436786ce0ee25a1c8a7113a0f341e0433798b60cda5a0c3d1077d2cee40188090511128e21884a2966b0fa41e583bc96672bfc14c829d086529ee57880ef164121ee1978d6f1b05177e5318edc89fb29ec538436995fe105c2ef41fd8c4e07f218ac12508b101b61c2806d0719065e57584fd062a21ec0cb83691d390cbe575832e8b9b2bac2e6433d95d60cf2368caeb0da10c66575831886532bac1944b3195fe145c20b865294f72e1c53d4b2d95fe1e742c084529657022c244870715ed281e4bc8a33140d2ca620f84c109752c9e12f8238964b013c01645158a22145456d4b238a2a15d2590caf1006e033a515c89d14552c7e543888d14e9) (q (ReplayFast.packedGroup 6 0x15a4453876d1e12138c0ba840f028e015c18882668edb21842a887c715e11d165718ae508f11bae1e880850709127e30888d907f6099c5b58860881f02b423388a5061a228c246840e880f229c44e8f090ad221c4578428f934e315c3a040db851e2b82056c89d1e1215a445380db015a2bc206dc87115e102d613088e7047102b6453889d1e1215a444683d114ee2e9465384b3095212e425782ef054a2bd41338af7015a015c09b811d0b8a10b4426831100fa068439d8147010a036c44680851e1222741338af70df215a445387c707e60f2c1e88ba50baa018c296867701da0f0c0028ae515c620743a28741080e02d47848acb149a2794485823c816b32a44f0897912de29442b78aff1666114c48580b50a361a444fc8adb0eda1b6206dc8a91782091432b89d30f0e110c50d8aff187e11442a484d8815b223472c8f09114e22744d782e90c06387c7048ba5194e31fc16386c105ce002c6128d490d8e0a941778af51a7223a436986fd09fe350c57b86f91a0215a41e88e6d14ee258c3e384b3097212bc4048e9710c2112c1f1886710d221b443589ef13da27a44ef8a351dd2127c0568af505de0a942b488e716ea10b431880db0f0e16dc03f86d90e761a4409040ad948e353c375833d11a218444e48e85086a38ac3818e41171639ec747837d06e602b42ea8f330b522bfc76c84d5148a1c947788f01133e174c0bc8edd14c63a2c73b8e611742389c70986950c1631b45b640ad84ce2f04122878701591bae57a881d0e861d040a38a0d0dd61dc43cf46eb84ce0a942b488a90fd608f42ea878714f216dc36d86eb0bd932ae78484b3095227b44f48ca994f216a428e8b32994f3c2417484b9095e20242b486190b92254c57a886104ce219c4368af10f8e03842168311028e2bdc37c8bcc8b0b28cc2c24b7992f22de201ec19f007a0c42441c88314012ce659c8198994b2bf4556861115b1328e3f3811d0fdd2d261e88b4899432b3c44e8c9f94062eb44da47b595ee1c0457b868f0efe1ed20e4c0850391327657e894915421f7444e88e48b63022c2d84c9b8d1e2a14325428b85560a2a64cc98712de167c57f48338d7220ca64bce7d0e3a2a0c39286ad06161abc2e58c959e023bc4522837d17ab2f5474845af8b5e2bda5bccac91466203c56b4b0f961e11ca223c641088e18fc5bc8af70e0231c457e8aa499272bc40658ae50785324607580e515fa110c2a88aa5113a190a647ce851d061e0c3c28c8a991b01f420586770531322e47d890316151f663dd87d898870f0c1998c428bef17dc4694c45988a0a62146c28d15c1322657e89490a6d321e3ef8762983f0a642c08c1e990b28e4075483b811620ec57b4c839d1a298a640c5bb0199285e3808a1698fb09bc5824c7b81160e122c3c58715f931e657a8761053204ec5064c7780ae2162340c3fd0512111c3404c7580f60a62639caf1034a1d841e1808d811226fa040c08d01010c5618a8afe98e32a1439c8a7c98df2bfc261843298d71e3c4ce4baf8f0e1eba0ffc7a903fe0a82267c3e5099d220e5d789fe91031fe42d34313910622041894c69938a056a61acaf502c230d2612c6c115ea34046848c2491d3350c6af88e898cf06cc57a4c65851225743cf4bc795e2235c067438f853e0e3a04dc13b141a026c23c4405866e1b046848ba71a8a10145e38af698ab3c042e58c5498c70f445444c6195ea067c054876098bf0fc458e4c5d888619125fcc4f117f12ef60498bbc98b70fcc1f58ada98b30a1c39d8b248ae331fc4b185708d3b382434e4c57828e067a62acacb133d0f6e1ed8af098a71f5c3c94c2b95ee17dc5b7434b95fa25341a541bb9a26345457a81bb185501ee03d809514193146564889d0b19313e02a826707e20392626caa11635312e4738b26899f133c48c4c498aae157c584425d86b22bca07bc5811042012412e80f701c925de2618976988f1f7c239487995fa07e443c48839186220c1894c458b02310e154847c98831fe45f0409981321162326c3fd0c9930fe484840a8bdf099c2f74c3d842a2072614c26d18512f663c78bd8987718f45944c3987aa0d945444c3784ea0d0261acadb033d16be2fb85ae9037188447782a084af095c40d4c338dd62832368c8f10da126ce57e8aad136530c657b86890dbe080433a47978d121e5a2efce8b0bbe05e2501c709140530be0a28a3e985b05d42b484ba985706cc14c4b8995fe24be50a896f0af51b4647683cf0b722e220d7c1af161102b62db81fa814b02b405286d0900f201c2ec46d1828a11e2099c12302661b421b6c63f06d905e677484d5125d05c60bc8170810f021c04d8a0c9853051c1884c278dca1792612c91f184726545d34c21827611e260fc13b147d2e262a786da8e7f1cfc3a08b88807f16ec01f4c1d87de0ef25edc5db0b15170e2e18288923f16f448f8b84973301f45ed4b7f8fbe190a582c0ed160928b64108b988ddb04ec242847682e305c414342bb92de28b20a9c6ed0a9e054c0aa85e5057525fe3fd8a1312ce2dfa300cd391a86180457b47e192fe1f821bac0ed06e9306e1ea89b70cf130666b7833c97bf2ab45ef430786060c1c1dd4be993922fa260bc5b3180930562d98bb8982700ec1ea80c8868b2bc463683448c5b29b4534862c8dff390437f4c1196aa189457b4c0f95ee) (ReplayFast.packedGroup 6 0x1ca052caf109c602941e8808c80e71624578405f83520124077803700be01ca0c5c41f15e21ddc0c5856315ee2bfc4b681c7039a072c39d842f17fe000451e84a6883f062c0e381cd03961cec0c585631335071e0c5856317822bc20c5c97915fa062c0e387750ef22a84579869915e1071e3b887750ad2062c3bc8aa315e6071a1fec287083e196a0e3c1c715462bc443887c70ffe154457e8af70f961da41fd884283171dd431f864107fa313457e4129834a04a40c547bd93523ba23dac86d11bd1dae49688348e3f0a741cc83828d2f2bfc3478a15043104f629484170279093e50a824e8a432714290446f8f6a1a3c10188d88803398473e871d15061c9464a871e85ff11bc18842fb95422a9c5c38a7082e31e1c12581fa82730fec3b58697137504ce5f28e8c80eb2b2444e894900ea20444938139146625e4505407590221f744a4891302e224cc099807515ea04cc0ba8823104a219c436856915e20424082897d04ce327411e82a10f0e175c0fd407592921f7403a856910221cdc17d835918a10bee5448a3310c505c650389791466208c17d813710c901d62b4881105d20eb4430886300ae172457a83e7118a05d4454826700c601d2099c979113a2a844088acf0c821ef44d68af10fd62bfc57b870115de09744dc8a710d7e25240848105020e04cc5788811021204144168825023a25dc4f0840082672e6c3208811159e1ef444e89ad0d7e2bd41528aa115ee1c0453887eb15fe2bc43ee89a515de09744f280851266252417f838d052e0a1c5bc826702e2321409983c293cb19044d68af110221ef44a48109020a041c4d880ab0b6e2e6c17f49e18ac2270617481da937328ec1cc858685ff0bfc2e28af504ce32141e182b90a92197a3f5cacf021204143f549a59022190402b8acf113a26b43ee894905fe209451988648d6f1adc3cf499f873a28ea4c0cafd0c2223cc552888d17de2aa22d4c96f0b5120364068a9886f72bfc14c858106f525fe28e851715f51cf60a381450e7925de5198c16866b1e8436c41db86b2318a054c26f00aa068a046caf10786023414c40a58042051405280a90a520cd40ed851d18dd181e57a84e3134917d62fa8607091124ee0b2890c883b158420e4327864e344c17382f719da2cfc68a453395fa2a942994189890a0622207c40f15e1054e37481528a97152c632470b97f22bda225c2d3187110161f885511276112a0fac70b03e90d3e1a7840492d70044634464d820e19324aac17118b1026e04d8af492332eac5ed48dd913a2552203c949080d161608285848b6326042d848d999362bfa44bc96b18a5222e4448c408f73304c5784133801e04ca267c3e516450d8644587b885a329e45d28a7283930d840e4428b85a20a2a129c253099d1d9617587648fc3225c3f044a38f2a2e021fac00f09450f6e1ed83f484d709ac74143cd8ac20b741e645418212043c55085408bd3007400c81ba8047008c00f81ba88af14742f48b6108ad20be04f80a108e5206657f8ed91791202651989568fd728cc4bf47bd91122f820f4cafd155a07a2298c2b90c5d076e2988335175a29c20abc1db02ad1db60a781fe8e5713d459746dd88fa2cdc23c418995e2120c1e1818904a62b1a34cc25f04b2092c56a82ef05e2239a342c56917ed129e39d8ae8891b04040c444598dde1b6a203c55116a10dee14e8b2e84d73a1452b882e84b315a443840dd85260e12056c0dd015a092c57840ad9e12227406e80ad174a229c2b4816d15ea099c578887105de0bc42538af683eb2bdc54286850d0e1cac2cc40ad815a2bc207fcaf504ce16aa056cf0901ba02b446e889d174a229c1e8848d16a207d43ef87dd1e1212cc25a84af05e20bbc57b87bd1e122bfc26783eb07e6130c2bc83d104d6091447380ff09020ccc4108259028e30d212cc7410ea62bd462d827c83eb15a41dd410386ee0dec32941018206040407d858083132c84355858081ff3c2457f84c308a604940c483a081bb02b446e87df113a22945d288a711463c242eb8a1b15e20f442b487c710e20c84203848d0ffe0bc425784b30fba1f3c06e80ad113a2bc445188a7174a229478485690f9e21c417882ef091a286c2eb8af7096e129c1338af481bb2bfc57b86f907d60fcc34c891901ba1dfc135823c81bb2bc41e88f090ad22bfc3ef8af70df21a6448c81f501fe03740788259178e032c355823d0b76022c0428acb0db211643488a5117962cb20fac1f515fd09ae40c826b028e11e234ccaff0f0e093412481f59042127c23c847d0d22051c0fa814f17991a4e038849e896f2bdc34786f90f0e16740a7881c894f25bc11e8245159617542d4445995fe28245778841107213d422c89811721071e2b481c680d30fc402a8068893f2bfc20a80d79042114a06ac0ed01aa036406b80d31919123678484b7138221c2207c3d1010a1bac4df838900de26e2203cf090952129c438428f81da1aaa056c0ad15e9075e20a856905d225da0e3c2e916ed02b657b8f09080e0ba4056846705621cec25987ff02ea138c451848d0ad222345d288a7081e051c0eb86930d32071c24f876d0b460fec4a3828f056a0c4401e805715e20f440428a7710b2277c36e8f0905e20bbc0ba84e30b5a092c5fe8caa8dbb1d1414c8c670dbe2ebc36e476d913a3c2420382e90ffe))) (q (ReplayFast.packedGroup 6 0x290e70f8e2713c522d61e882d900760e8240cced90e1a2a0c45a881894730f9c25784d689b7136c57e48ab84de22aa518c2e9169927ce1f889f2831f05340c74a0581ca154464249f98aca2f724f9c055177923e641c883709ea2812351c6a311f1023e02485128107020c047835b0382195a130c2611609156e174855b183927962dd803b0db1278630c894d0c8521662dc86da82673964351813288df1bcc3be846e829b053442c46338bf61d3c479863285231054177829115c1273e57b85fb16dd125677c8efb139e125423544e790da2e8a1fbcaf515b60594506434187ee139c1a0427f8b7209fa06ec3e101b9273651c8c5e85570aac57c49cb914a327a2c9c9670b2526ee30c86609373152457e49ad85ce0cdc36044bb85ba158425d49a98f0e1dfc11f456b868615ac18544e195ea0154521444d84c213841fb852f089926961f384e313f925ee59c831084a7291412949778ad225f24b6c96f0b3525ae4748ba88ccb199431949579a7223a2455c3b918ee038a0cdcaa30df225e429e819a8beb22ac2fa45318a6209aa2bcc5791d0524de57e87dd146124d615484830db91bc61e883ba8dab1b5437886a51c55244e03b81da83cb07940f680e28a6b0cdc29a48df828a1a52466c2ef05e217521eec7fb10ed0ee602a83f101c50e4e1f883b8871702241c983dd07151b9e57a814513e50cbe6bd86e7065d23266848ba690cb26dc1ea83ba906b1b9c19e482d80ee2d22412c0850cad208e20b85388f670b0422a47af92921f5432144138726104a3d6cd5d1ae51e4e26582a08eeb387c3018bb488df1e243bd446b91de1dd217fc46b05fd06a657f8af7150a285434b877f08dd013602681a903451a5634a8af4829b053443142bb95960aea3afc619129a0852394c78f0c3207e2382caf500aa1af657a81410d2b13ac18845cf95962da22d7caf70e0216622d2c05707ce0c422bfc6bd12d915e66458e848aa7209441186d8892306d4584448b914a1eb220fc985061a119c3d6439b8a3a145c16843359db22912199c51907360e0a13dc33b1a72182c19b891f0c022bdc34a8b94826b10446134123824604d213bc333091612444ea4265900a2da212dc68f0669094e778872718a9093e42c826510c1088623d8afd155e2c6210bc579083e008404642098aa6094a103caff082e208422f41c595fa071437d87010e0e1c141038af11676082410b85b716ca2c0210bca6f04762bd2104c5690ada2da2103c5d716ca2bf20e2c7fb038908161ac8754838b2a1457881c5127224dc49a8205038a2a1441387290f8a25bc1ef87c50d1e268413b822104b6081c34785fb0ce1081e15089cd0fd21692102c7ef0fe2173c542882715e21ca43e2868f12de268413d87af040a16ec4b788270d1e081c3af82090542085c3c9824f0b5e175a127c24f119a15fa3d7cb0b139620722e7c5bb0d1e165c466867084b709dc110827b040a2f4c2d241c5950a209c39487c50d1e25bc4d087b3106a173c110825b040a0a842fd81c484b71f14542868f12de2684413825b01162bc41e885970f5d1ca64b78ac314fa2a7a12dc27711921ca413c825b0805209e4468afc902331ac5c7899c8fd720741e78bed05410d864bd83608ef300cc4b547758c422d640dd47098e1229623b7c5d50a191da61f989d48e731ae41628b2715e91cce16286b915ea097c121449b89362752373c1c315ee34e46034575849a15d2335c2890faa19aa092caff024a106c22e457792de15da34ccc0315f91a1e317800304d519ee57e83cf0f9e2224644465b80be2bd2318c5690c6219ec0e0873b13a118f63e583fa808b0bc402245898e7215de54282d0888f1f2c43b40738b16255a02fc44700e6105426185770ef22bf402f8aa512de285c57b45778af21de457e805f07fa107c010842515e1111e578824b14f510961e8808c838f0bc417781c70e75107e2bc837a87fb147428b8a02831728bc51a88c280bf017c1fe807306ba2bc412583d101121aac03789b080bf2bf42b487750ee2017c31e8af106ba1f1c5d282670c32107c070405f98fe0b1c1338e6d15fa0ff472c8073031615a44cd87ff0986105402f87750ee21de449082dd05d20bbc1788e971c122e9457b8d390f9610942ea8f330b523b642bc8447015a180c70f8d4f0d820b9c00586250d92351c6ae8d730da61bf427f88d11d0a1c0c5418827148a0df47478e7b1716390471589c9067a291c6128d42888f107c0fc805700920fec65489e90fcd10962b48bc115e1107e271873d15bd0ff657e8af700e615a4558899b05de05b457841c782820ff20b6cbff05e210ba052c2dd185901ce57f807315fa029444e8afc814b02942b4835d15e22d1c17782f117fd029655280a5150a2bda052c7750ef225bc53c407395fe1de40398563193e2bf2039caff00e602941ac816d038e2bfc3bc873915ee2a1454b8afc838f0a945788b4705de2ffa0b6c2ad15e22f040e584a6814b1dd43b787770ef218fc32084470e722bdc5428c71084a1a1c399859880e72bfc3bc8c9f15f9017e0c587750ef205b412f8073046a070c0df81c115ee017c39d899b15fe02944b786e6814b07040df873b046a229c4388af080bf190431f8af7038e2bc402f84c3082a0c3457e82d1113a147454285770149071e57f8739150a0b4457e40738ad2) (q (ReplayFast.packedGroup 6 0x129a262c165098912ee27184c109752c7e65283fa9633289c27b4afb882e14e2545caa1163d0b0e1618a8a95ab0fc407a84f89533015c0a3819c91371824144453b8a762b523d2caad0f49200656585768fb3200444d87d8941f16f44ca8b9e937b1ea415049bb987e0a82057c0af165d038e1f880e300ed257e2ea857c8b9f1fec2e7453986b2145c29c40e380c6038a48fc6b914362b2c5004869900a1802433ca130b1627fa42fc06f09b11bb63768c4482ff06040bf81a08ecf0b643b348358d162f5a372c6e50c5d20a654288dc8fef14941f98c368fc30a7c28b806c8faf0f840428090867f2fd419f47ad88d613c20ccce130331050e0a581430db5177e73b85de89233a0c7428531073a0e54248476f93721982372c6e50af103e62c080f901ed1c3639d83ba8333247c0cc46a58d122c5219ac3351de1100672c84008ca728bc5078a0088470a7c28b838c81230a7c28b8384811f024407680ea803b2bfc21186528037007400d83c3011d1a6e3fb86a4893b2a6476e433f97ce0cfc4dd42539cf61c347478a8306fa094a18bc5250a3e2c2205dc29f062d02e605c80bb165d07ce0f981f701c509162b28ae482fb13d454e417b80c21cea017c51715e22bf445187d5154a1fdc000835907a2101c32188e5088600bc17885d5061e1cec0bd8af70d3605f42b0800105e217543ea835907a21be434d82450472228c3bf842b0c46294c045876e82fb0fec5b98860805f2bf44518aa50faa2bc41e88359080e14dc340869b0f5a0ae457a856106b22b9c0be895f07d60fcc1e887d51146109c000810f097a12fc4de849d00da0e341ce839911ae20d414c802f0bdd1eb657e88a30faa0f441ac840711ca1fdc00083fb10c22bd402b89bd093a281442686eb070a02f44aa476f90520ffa34dc26715e91a0657e8953048d05f628b8427000205ec0be86810ede0c3c5578afd08861eba340c1cd02f5043e0ba890c82132be43eb87f7021228cc42f410d8fae2bf445181e882132be43d68aff15ea2bdc28b83590ac205d4411886b10d2219c43687e10a2e0d642b08109021a043c55186f90b461a6c136878f0f2a1e342f688d301162bc41e88239070a0fe40e684f50d02129a0f4cafd12a607a257ccaf502ea2bd457d87d7154615840008af905e22c940278b6704ce281420680c115e12be65b38af895f70424087846715f92be62ea88a88f5b1eb4087810908ce2bf2570c26d0f1e08e255acab515f91a8e28b876e82671a8c099447588ea2d8c23c483595e227545e34735850e0e9457046a58f761cd2289c2dd18190b264b182c91286306441a8d59178233b42de44c5898a12ea0cccbe713761a94713405b87e2012a014c05b00520662049c09300aa0f0c2894aef85ae0a1a39fc74318521cfa0c8c7ff106505a60b481910e7d0cde19b8b851a0214d2574cafd0c3228e2572c267047125ee4bd8af495ab2b5457b4adf95ee1bcc3bf862895ab21ec3124ab59292063a553c29f0a2e1baa22cc5b908b111c62b48470953f2d540dd8b829533298c3438e8a94fb2bd402a826700f9250e5d38995058d1cce4738732924f250c495892694132e0c4ca860a8ccf1d8414c81b31629183e57e860f0ccd138657a826709c124065128a0891fb0afc48088fd054129c65be874094732bf44a98ad8941316dc12d49e18f8a24b441e493795fa227c49b445f88be2d2c22d45ff9ab23062110c1450bfe0882163c2c7170a34045f546c58d8a2a624e4c5c110161b1c3598a9e859329cc16449bb9c862e2a4d5ce4117191b5655a86d4923f2ad4716489793921b52193c3271a8d002e193800a85cf0b9c6a3480b85ce35222e0c2e700150cee19d85c08c170cec30545bd8676351219bc3370b791b0619b86c0858f0b1c2de419b9592066a0e3c165038d1c2e2a889ba8cd7202c335445788ae2bfa1a7c34f0e1520264f08afc8f5f226c3d745f58c6e17d23afc75f15f90a3e1478af08cf7046c33d4779913a086a33fc96710110b5e16b877882bf057c33f48038ffe28e2319c6110c650d8640183608b0b041c2c247ad8fee225a300c94d0eb6249a1e6c7f913550d8e16f856517822ffc1b1881e867b0b742b08bfa84b71dfc12d4319867a2bd418c898712de2bfc26084e301490c6619e83cd0d720c643428337123d0c666bd8d01064e282418c8ba90d6634e46a343cd9a020c9c1e68d7b0f5a0f3430047ad94120c645d486b31a72351a300c33d0d0a0cdc48f43cd867a29f416e8af507ce0f345428aff0982105461643cd95961c0457e8a2b079a0b4219ecd01064e0cdc6128a71067a2a9c5658d0118da2bd44b18b6d18fe18043918b288c032b2c3ae433d8f5a0d44300833c958f2b2c3918708954f34041938337184a35245388d7b06322ea469c88e885370a6c3b04a998d8e2a6248fcd7b0d820b9c676891f14e2352418c8ba91a7223a24d6c9ad1af629c46a48319175234e44744a9f97520c6254cc96b063129e650d8a7894fb2b2c5054a79959220144ff42df806605cc16f8b2494e70b1c36047ad9a92351430245f9959625bc2fc46b39a9e18943d6464d95a230ea085c6f302161acc341864c94e3002c6a486c6825313440944a5988ce26d2504cd4f00161b2436386251a76351a40bc8171411291e4468afc916b0b7c45a467f828219fa278c4f11821) (ReplayFast.packedGroup 6 0x2f5c70987751cc22f5473b837d148a3bc478085cb09a60c2c10785bf02f23b745318e8b0d0e18bc09d8485028616ba03dcaff082e145c1ac83d107ca1a8c2f7851f11ae092423f820716621a4403d829d0dbe1b641e181bd0b7603340d08089144516be43685f086d331b469c835e86431dfc344874d0b5d049e573835907a22bfc553809106060c844db808b06d223d409345b195fe18bc34383df090a1caa2ccce831d0a18bc481854e88ef09dc2758c43027611da08ec4a50239094612887b887830cac19183c0811b006c04640bb89a202ea288c3010a21162656e8bd8806b00d42fc457f8aa225245f1452598da09ea16ec62f0dc61b92097ce09025d052e1ac87d710c900d657e80350ac2052a100cb15029e2fca0fac95310c1076e0a787a918620a82037c203116d00d657e814b00de1d2401a406f95fa01bc0a54167955e2dfc36e406f8d1e1dfc38083d115fa0d640f88a850f52166420387fb144a1ae4100403595fa00d42b0814a806b2bf401a82e907a228c40ed8ca0806b00d457e814b15fa2b2c1e8852502ce01bc32d8afd07a214940fa8acb02ce01bc3ff8a250d1e1dfc57e83d106b2101c3798777029e2a9454287cb0d1a10d20facafd15960f4429281670ee201ba0b3c3bb15ce0d7464f406f95fa1ffc17882dd05de01bc0b38bff0295059e3798acb02ea138c1e88afd0efe1a3c51286b70ef6059c1ac8aa5150a101c3e5868d086a141c1ef8a0d0f761cf430b87a080df1ffc57e877f0d6e1ae40fa806e8a4b2bf437988288a2b2ab43d2863c81cf110c07343419c261dd473042758a4a09d41a0419d833a102c0a3826d1339141e2dc87f484032c540a78201006a10d208cc62108d6046421a42ab88620aac14342bf8ea20afa0d9c13b03662832267c72d0e5e190a043c9f7010e0a62262c6170c8513062c085f0897f06fc20d8b5a80131e4400444af9a9e18942ff44478116187a213ce7b183210821f2c4bf0a360f942ba442589820292210ce091c3e180c5f443158f020c52204c92d1101017602e836e86bf258c63f8571141104be709877480bb2d5402e401f8c4223bc09740198042007c00c842515e10d560158b2084a71b540b484ff04a50b0e1fd87d10541046e3bf811302361e5a0d4c6d502d206a215dc049034105a670f8bf502d10a362b28afa84672f5c116caff09aa3b6470f8f090daa2fd40b484ff1761088e5c181ad96aa06ae70a8e2713c506a627f88188253092c01d81288307110421f86ea82f7141c139827682d32f9c3014035806a052c57e41678e02272c2c4414b8e02200209cca47154a21e209bcc23066d04be58881ba823b18946a78b9f1ab22f5c69c8b8280e72e0c0a5405d8d3a1a8201ac07315e200d402e8ae705de0bc42ea40738d7228540974035806a1ae44e985bb023a017437d8ad1101e2bf409b807310ce06ac58b8147045a05d42d241378df618fc3ac82230bd500d601a813713822bc201ac997006904de02e81c3006a2bc402b8137132e05943fd899707a20d64519896717c60eec57e8551095e1f745568843029a143409c4137806a2b4433f813715fa203c2bf8a3312ce25243ee8aad17a21f640a68139147a06a20a5cb550d3904be565896c806b2bc401a83d106b20eec02e88cd0d72173a06dc729088d01be5428467057500d64028ad10d7200d4097863f00be219a01ac6b900ba2b44111822d100a26940378af100ae25ec09d814106b20f4453d808d006a059421381a101b6060c0a5817b127500d602e8af107a21ae4568822314f608b440289a500ae25ec09d808d15fa00140a28147046600d45098ad10b36261c5dc8a35145e145402e86fb00de11bc1118805035a059c433811d0b8a20dc41c881d126224ac4c6898f13122c2c3388659153605a415042338466068206dcaf107a22eec4aa873b01b506ae144858b0f7619aa0b3caf107a20d643ac808b0bd6052e57889bf01e603c40d581a5030631cc64984cf06a900d61618987101e2bc41f0803b15a2017402b803506b20a3402e805702ce052a146c9a5045a088c4bd80cf027605041e188b5051a0e821aac31715c615ba161c80f15a213145b8414b806a2bc41f081cd039617540a58431136e0a4c39a414b845a31cc0d0406f80de2014509876b023a1f14496883d15a22124423814b12e625c451e82c282972014568842082930d7c577406f898a0d540a4814b00de2bf41b6840886ab0174578803b15221bec1ea83550cf62b7c1504515907e21244fe440995fa222456885c5101e2034204858b182a166c3d3884f146a28442f28c888a231bac4db44c589c6109c262450d8de618443a7873e881f2be445984f284b7275450241c7955a185c49b41a98eb6226a037c77d0f121d2c336405d95fa0174565896f13b101760d486f315fa284c578805706b2145c1e88aa5159620a44b78a17114a228c2d98ae70ffe200c4ff84b900ba2bc457383d10a2e0d640e388cf010a103c125805880bb240412d877f0d1e16c42dd88c7136203341c28a9900de0a7402e866683532bc40d48afc87ef2a443e28649125a22243d887e30f3107c61748c6283531bcc509805715962a94414896f142e229c45288a30b662b9c40185cf095212e43fb81a90796109c26783f70a1a147c56d81f087ef144428a81f187ee06840a081f1061e))))) (q (q (q (ReplayFast.packedGroup 6 0x1c0430c878f0e8601345528acb0e020d7412e816b14061c8c35f87110e1101363a98a29028e2ac41e88acb006a2bfc06d8813045e08dc11a804d15fa00dc01a8aff01b60b945528701014a28a41e88acb0efe1ae450d8b29158e18e45798a5910260ac42348569046e08a42dd819102b60e82026c2e509d60f443b2815d009a057c1438085104a26c40358299053a1d141ff898705a105ae5528acb0e020d7412e8a030e461c5c20f40db95fa00dc00480a512a62a9438086190f1e1d0c3a587e507a22b2c3fd80db145e05ac4f489df13de15a41688af3077e1c5438885ed17b2017c10087cf11ee1c2a0b5c0a5026f2b2c3bf86b9158e1d72052cb67014904ce2718424814b00d457f80a505ca099c099816b02c2092c02a83d10e0a06840c283a082672bf455287010d72286c3bf83f1163a110c133803515fe0b9402a84eb022e08dc0d0873f17321164605411784ce01541e88b4d10260bac1ad83a5138a1af2052ce6d014a04cc252822f046e15a43fd86251a9e31fc53985c10d92258c57e8037156239645658f331d2e00d435c8a1b09da34042d58c6d1a12045c09b8571141e202c6ac8d390d6630645c183510465029673680a4826715a43128d4f18fe29cc2e086c912c62bf401b8ab11cb22b2c7998e97006a33b41638d0118da202c2de86b3095e0d4409985e9004609ac13d822c8267387c30186fd09fe0b1c63685bd1ab23c2457f84d51dd23b643458bd702d2325c73087751c2a34e429541178ff63a0c7428a5704d614c41cc81a510da31e40d080ff87ce2dea052ce97006e045c0b082670c061fec70f86251a9e31fc53985c10d922bf455883d11cb22b2c799803515fe1ae450d84ed1a0203fc2d68d0904d6250c40589570266105426180a51c121b4c69c86fd1a8613fc2578421103202b41fe8216826731fc5398d0912862bf413584a50c4a353c2e086c9006e2ac472c8f331d2e00d47848c6d0ae22e7c69c8d59095e0d7c1a881a8822f099c57e80370c061fec70f86251a9e31fc53985c10d92258c5588e59154a2b2c7998e97006a2bfc67686b914360b1c276880b0d66045c1298415084a382436986fd09fe3404099862111de007c1fd82a101da1f3c15f8c7f19da0b1c69c8d42857f12bc15f80ad060104ce6768c7f17d62ac472c8e1f0c0618946a78a730b821b24163880b0d66382436986fd09fe2bfc26a8ee912c62b2c7998e971db22e7c6ac84af084239ec38e8a8305922f5c70987751cc22f541be86cb14c604cc34e8d3918da14aa129cc7f14e633b4163880b0d66180c70f803515fe135477486251a9e1704364896315fa00dc5588e591e663a5c76c8f091a0231b42de84af06a21bf427f852506c6295c129436398da387c26a8ee912c631fc72c8e970a4a094c0b48e831d0a10041cc81ab037634e42954301936a28144f48b7a859333b45f58d3917050afe6368ced058e16f46ac8e591c1210846768aff09aa3ba476c881908023a0c742877511fe0e64709846b1069045e63f8a7319da0b1c40586b30d721fec01b8acb143613b43018e1f0c4a353c2e086c912c62bf45588e59154a1c047998e97006a2bfc08b81110f9618bc3b882bf082a05d4212850d1c12015c369879f0dfa13fc1648d391a850b262578421103202b44da860906190afe57e8117022218bc5398ced058e202c35986251a9e1704364803518da16f4257835104f608b2128ca331331087650d87b683532f5c0d4420f8202094441041898ff6062415041f985be17520a9c0ef0092281201bc565006d046e27586ec806f1fec0a9803715fa15fc5528afd023622344c087ed03130fec3f8415386b20d8c2b28a1b0d721fec5658035006e0dfc3bf86f315fa144c2f38c0d060e28042a88301146a046c3688aff082e223455288f5155222ec43981db0b721a4436d845d02a6121c15f41438ff628cc50d84e70fba26cc1b08aad07f60f3c29f8ca30c2e2a52093c1430fcd031e45180c6806f27e401b40af815e28ea074c0ed011203a403589b0806f2d9c2b28036823b022434c839f1361036e3da80da811b0f4404640c78faa190a01bc03515fe1c040638acb0efe1ae4573828d006e0bc417784b90496017c4af403798da1b042e080c7094a2b2c6808d09174e202c36387fb10663c241e883590d7200d457f84170e021dfc1df8a1b0c4a135477486031c3e145c72c8e971db22bf46a786b3024e2b1c7048c7f0ae21b4c1e583f30592047437e81891cda108470984ff165e39ec3ba84f50e3a39841ef8a8317aa39dc392837d148a3bc478085cb09a60c2c10785bf02f23b745318e8b1d0614c41bb803713b9031e2b283d106b21ae4565877f006a2bfc20b8701077e15445738a1b0ff62bf455285af0f1e2f643fe86190e4618d429c843d0e7a07e4505883312d21f2c0178add12960ac423484350e7616ec2d28085043a031a2d7c03515fe0a3472c86031c3e33b417b85c118da0cdc40586c7006a1fec35c8a1b15fe1c04565877f024e38244b18c7f068a283c30286d30dfa13fc1e88e6d04ce0d641df83f30796154457384ed09aa3ba474b8ed9095e108473d871d15061c942d782f105de12e4254807a8b5f33b4636833712c631fc1a28a0f1a9e35643128a1b0ff61ae4276877f006a2bfc26a84171dd2396476c8afd1e1223d4680832106d2) (q (ReplayFast.packedGroup 6 0x1fe450d83590c7e1e84380841509762454552805f0ee21f0c36c87cb0b76255404281cd0cae110c250407b82ea0902022c24100322bf44a4804500ea042c1134045848200d457f8019159e2bf43fc8359113a05d4133856107fa2a944a483d1082a138c02282ef05220f1406a8762808b09042b0801915fa252444e83d1159e1fe41e6803515fe00bc0b684e303e61c0420a81750976286c1ac877f04ce0ff455286b9087a01ec1ac8019159e05d457e889d006a2bfc1fe84150a0a17541788045009e1c8460f8617165602aa03dc41d0afa147c124807b09c60fd40a0884d0d2200f402b8553098101ee13c84a905e21cec03d80850cae26c422183950d31035606a87df07f509e648683c507d60aca120c019159e1c0440286b914f2261450d8547147a11bc57e889d006a2bfc1fe8aa5180a1e2c14283d10efe0b044a48653079a24ac24985ed03162c2c1ac844709ea0a7c1ef832111fa09e43f98240888f111c1c2448988ae14da22fc995119106be7808b5706fa23042488003035d001650d877f15fe160422f84e315fe2bf408d829916662abc00284ab0a1a26ea21ec0ed01120ad406689bf087a16ec52a409187c20242234cc210531117602a85370c86110c22e88c50b020cac216c479027610b222fc5b915390fee32f88e5140a054c22b83fa88bb03bc024852c88af02241cf84d8887b02240768c8111f110be00185b90b022a721fdc05710c20fec15c842d85320e6451d442786b20f44253830f010a110c3b784d8883f254c30a84f2867f1cc419f41358da21a2409a8b14881f2c5436d86830b6e119a19dc725118208cc1be8b570675101e519818e88032c7c43143e588e614bc41043b19c3e1bf430143a988b20a820d7ce831d0a09ac1ce8395035d0e6e70488e91a862ea4210826f06ee2a0c73087250eea08cc709830b0a760e2e11685e90046172c1358ac086a718946a78e1f1a862fc40b486d509fe0d4a1a0c3771c120d021bbc26f1cee2a0c129872506fa08cc1b1cb5706163c0418043539d2e39b41378a830e4a08cc185822d0b963c045ab837d1182094c7418e8514ae39dc1cc8e61044706ec111434f8fda0f3c2a88b93180214fa1a3c72516ae0cfe119833b9e020d0c180c5cb04590b7631782dd0d49065e1a38e8d032d0bae745835285af34245c242c9956e1c9a15fcab71de50a9e522872684f739f4748426f9cf61c3a129ce7b1d2108de2e086c88017002c36442358b821b1a119cf330d5908be79986b0845b3ccc357422981161222113c40f15f9083e1078af0827304e457e408f960a023a0cec5430339085e45a8af0836706cc57a412982c204a2104c6f9105107ce2ac87f683cb237c57a41c5942a07120f1ca8508ad06a62aa83e4834f0d5c3b341a588be2bfa026c04d067506463d78afc83031c1c2fa4115822a19ea0b5c00d05ad04de2b6892281070cfc0b4404d866e16f201bc06d01061e6a00cc137009a006401b87010d721dfc57e87fd014e2b2c5528ac714b22bcc158873b04b1059e0b3847a826f04dc00cc01916cd05964c3879d07360d6c37541219a0215c2047c375011e154463b40a786b60bd2046c9b70e6900a651384608033013401a8aff005212fc00c83a5085e013c1d883a903ca2f0200cc01900531ae457e8037006a2bfc3808acb009a2a94558808d001239640a2896318fe3ccc74b87fb143613b4014835d06ae0d6c12e8a031cda261c5408a7f1a72029c4f484250242268c216845516f504860b28c6d1db23a5c73686031c3e31fc53985c119da0b1c40586c711d2382436986fd09fe2bfc3bf86b9143602943818a831a8618944b1833b084e39b457f8a1b0d721dfc67684d51dd2258c63f8e971db20294747837d0d96298c7458e771cc21dd47098d01069d029e5398ced058e202c4748d43138a1ae43fd8acb143613b42e086c70efe2bf40048625028a09bc57f891f1a02269c37389f70b4a31b422c804f014a0cec14388e7183204fc1a88691045a2c541a78c3301b61532014c03515fe00dc0268afd0efe00a417a86b90ff62b2c50d84ed07a22a9413984150ad205d412c840707ca0f2c178873b0c620ac409082490d22208436c86dd0b6e1f7c52c8467098a0c32014c6b9159601343fd8a1b09da05141378029006e00d457f87011596013457e8aa515620234680875d130e33b435c87fb143613b4301877f028a3ccc0528e6d1e1231fc53982c71016258c1a28c6d141e18142e086c71c3e3964312814515fe13541378e971db234e419d8c1906a21bf427f822d0e060d3c5418a5d132229141be8e8f1cf6108414f816b011602242c081bb003e1b7431380a7110905ae1e883850e8a14640dd8375051e0e2c1f988d682cb0514137801b02a607dc62340db88aa251408c84830be100a601480ef13ee089c06740a594ae14c4135858108b2053c23d869103c61942046c05b13e631f41f8805503e6046c4c3841b15e620b200cc04d04de1ae43fd8acb143613b40a2897b0092013c1e8803515fe0064139816509862d4430383eb034e0604104849e80331ae43fd8acb143613b40a2803515fe1d744c380190b021b7423d81ef03c607dc0af815d104a02341538286809b00dc565870115fa2a94052878f0c321d0c0268b5d12f216342a08bdf0e2222942d98588809b2bf401b80a5154a) (ReplayFast.packedGroup 6 0x3c0447581791dba145c002816f02e60e044118d4f0c4a180c70482671a7239642b98ced12c631fc6bd801f0a2e05bc0b983811046353c0bb86031c1234e420b8e590ae633b44b18c7f1af61e1c126821f04920814636843d012a065a00fc23f0baa0a5c1c2806d0116234c3a7801f012d05fe2368d4f17e2384c3ba8e611cda35ec2b98ced06d22d5434e8c7f058e29cc4058d3911d22ea472c842109aa3ba41378e7704f60d24392817f1dba05e435088eb0cfa212a0bfc6031c3e382472c857319da258c63f8d7b18da0da40cb8b550bd2008c34e826b0d420baa055c579191e0b74374827e812f31b40cb40958a2e297405581ba80bb2bf40028267004e252444e8095004e22744a4816f02e60e043eb89c50412017204ac2390412072c16f81f900bb145c1c08aa507c21f843eb8423053e105c133808d136e167c1e287df07d60fcc29b802f02a60e745a981a5053213242668a27012a025c46b876904f9009e002826713f215941ac83d1077e1fec2a88afd004e2bfc3478a1500ba1f745198967063605342c882c50ee621fc40e859c80bb3a5c0138ed7000a15947368e5913f231fc2b98ced058e26b46bd8a73101634e44748ba9076213fc57f817b084209bc5418a1515fa2b9c02e81c9160e05142948521100620ba02ecee9058e29cc40588e9175239642108e0915fe28543478ed71a863c246a78bf10c4a384c3ba8e611cee09ec1be8b570e6205f42e584d3068618ac542896f1a02192c5f581a31dba1a9c7768efd1df2157424a849717061a1c02e417d9dd23c047818ef91df615747768497093905ee0028a150d1e159457383d106b20efc133881f05b209144d48177138a2794187808501a60332013c35907a200142b28afd077e15444fc87fb0a2e052c50d80270fba28cc421886b140e2a8426b8a6914d62aec5278ac3160e14540bf402795fa1fec0138a6d114a228c5348856804f13547748e9706b200142b28e6d1cb227e463f857319da0b1c4d68d7b14e6202c69c88e917520ec427f814b084209bc7048d430a2e208c5f88e130eea398473b827b06fa10ec39286251a9e2bf4784822106b20f44002856515fa145c55284170296286c4fc83bf07e615443fd83cb044e13547748e9706b20f4400285651cda39644fc8c7f0ae633b416389ad1af629cc4058d3911d22ea41d884ff029610841378e091a86145c4118bf11c261dd47308e7704f60df421d872515fa2a9420b8a1b077e15443fd8ae71e12099c0bb8a6b11ea135c4018abb1586001c517817f0fbe1f3c420802702f6105c25b8449127a08fa0bdced916ae3c042e584d3068618ac0bc8edd14ca295c64782dd000616e42c0807a804f159428b83d10aea05dc1ac8afd077e0fcc1e585730fbe1f3c0138787096e092421582070d2205f2013c56515ce009c1ac8517082e0f441df83f30796099c11f85050baa15bc239829708fe126c410818d02f60e12113c24510fe1eac37d824d1042001c1418abb149e1414215856f0fbe05fc517818e844334045f581a3173a3c042e584d3061618ac0bc8edd1db206d6542896f152d068e72c8a6519063a0c7428a570d420e6454f869c82ff2bf429b88e5099e234c0458385071213d447f8c8b07be1fa4150417d829e26f20bdc83b04f9052e2b283590296207c0b7824482db04d451085e48127024c155412b87aa145c1ac8089023e0e3a087c517071d006657f84d102fe0a6c0d04005800a00645688afd06da222c3208916821704ec5e240af95fe0a7405740318112042c01883a48217022442f89be81f305144a6889d044215140b340058032001432640e7913a0e1459581910511012e57f829f074a0a1c046806d18ea160a01ac3491cc21c9473b823306e20d8a002cb67000900ae2218b1c801324241d44005801209042728019006a2bfc57e8415113a001412f814502ea06a422680a90056012c0da86770aa20fb4221882102cd00ae582893500aa046c2c08299155e148c36e81b10fbe096a002c009000a03b46274005848200d400c800915fa227457f8acf07fa1054133817500aa139453e80050056313a002c6b915fe0a641bd829d000903561e8848881570c5c1c88a3a80132d9c00c800904be035405583ab06e902ae00c8afd048222744a4803515fe1054004825f035203542b483b30756043c25e80e701561602073c273028a138c61781670a46039a06ac009048200d457f870100322b3c12f8afd129222741e88415028a06a40ba856904e60354242847f0906120413b80f90ad2138c0ba804909f2068c1d681b504f103e614c80e902561aaa06ac27309c605143fc86dd185e08840b387df155e148c221878107f603c413c83ad13d222aa055c04902f500be552848902a61602004c241006a2bfc0ba8a1b09c6099c00c8acf15fa22740178a030e022a9458d83fd082a10942718a7f15fa2a943fc894915fe1c0420a82c1113a2b3c3bf86b9001226144f48983147a0f34237892b0f6617b442e887500ae102c2a682bd090e01ec2db85b9061a207430b873e80f705f441c405f95fe0a7c230843301f22eda022c26f0d420d2433e8346805f01ec120804509c6158400c8afd113a00d457f8acf07fa2a944a487f907a210541ac802f05de0a441e2876304ce0352017c019006a2bfc0178a3d0d060ac43bf8afd1292))) (q (ReplayFast.packedGroup 6 0xe4c1f88365047e0efc0618a5a804f15940134093882e13ac49a813d0125009e002801d02d6099c013801d02d6072c2254027847205bc225401d8aca00740028267003e2bf43ee802702ea22a420686fb0f0e02045568095111225244028406812b007c00280271152099c00e83f902ea073420687870df6020404a873b14662bf43ee87fb028610042a88366812b2bf455687dd067a2224519880f1569009e00e8afd0fba007c00282671466009c00e817714661fec26b8a1a804f103411c87870df62ab43fd8081004e01d41b08143111e175c3164027804e2bf2040c74d172d01d60e5881f05be0d92013c8891569007600e800504ce05d420686f9003e2a1c3c388a90a1607341fc8573004e2bfc34780d4803b007c5238a87000a099c57e801d081a08e437c87870a1610ac31487fb00ce207c03a801f15fa00142b98267003a10343c38a870df210ac11c850b0ff62a942818509148e207c5648a2b0102001400e86f904ce2bf400f8a870472142c40f8ac91456103421587fb154a142452389e7156a1f7c2cf81f8810302044ed8ab5177e07e2040ca870c520454150800315fa23740ed8691034a16041f08089023e043a03ac8dd15fd019e0c48a1b11760f6c2d3401d82de05cc1b2810915fe105c08480050ff605dc00f8afd148e2a1c2b982670df22604552801d047e26a41268249085605fc0338a1d00ea045456482a11456000c4ed8ab50fbe32644e282ad0102245c2c085c50b6a15bc3f384fb02aa1b840d24067800a15cc00f8267148e05dc3fd86f913022bf4552801d135205fc543823f085609241268417021205bc26b83e700ce04540ed82a10d22000c04a80810b0225fc0d24095803e2bf4002857304ce1fec0bb84d70df22a1c00e823f085626040b78109135209341248a47154a05fc1f38067022a076c3488173138a1d5c37c8a87159228ac20b84fb034a119464c4075882e0f2c2f383f310422d4a033cafd154a260420b8a470796179c60681f30aa226dc41088bb0f9202040ed80030d22069427d850f08f6289c085401d95fa2a9400f89810df2189426a841702123b6400287fb02ee18747368f09148e3ba463f857319da0b1c4d68d7b14e6202c69c88e917520ec470f8963065e070c2828bf51a9e01d4381809502e6175410f85030a0a073457e8aa5003e260437c841702121fec0bb8a47150e207c14a8115159228ac329812b0f061e140888a1d13b6007404c84830786178c2f08ad31162207455a80030fbe10cc0c980670a5904ae37c801f150e2b2451581730baa0a5410f8503039a105c0bb812b143a262c00e80990d22120c1e185e30b1d04ae00285730df2105c00f8a8703b6137c34882a1034a000c0958580812b04bc50d809509ae230451783490e4a05fc3c18785022231b474b860b06fa2d545ab869d1e02398c2ef88ea82ff2bf410e84df0f7e1f2449c8a7682232bf44a48ac902ee13b426b8a350bca2aa464484430fbe064c2b78b0f160614b2084c0050ff605dc00f8a4704ce15cc0e2896f142a25a4564881f0bce08fc2a888bb096d035634689cf18562bf43fd880d142a042406a8115067904262eb8a1503b5009e57e800504ce05d420687871152073437d84e307f2007c01387fb1436137c06a81110c6618a43a780f5149219d41a78683074e22b445785d881ab10242d389390e1902564d5860280eb1bfc301401f800a099c00f83f902ea158c20688a9039a129c281807509ca015404a8aa301aa082457e40d595fe29f457e889d07a205fa04ac005003e158c454826707f2073403a84a702ea025457f820915f901d600f80d502120014133856311520fe40e684a715fa071c03a8a9481ab081c57f801f000a099c1fc8563115207340ba84e3094e142c2818afd113a2a9428485050f560f441108afd129212042b787df02a60354644899f183d088639d81f304f1081e57e800504ce007c2b188a907f2073410484a681e70fb40798a5a835b2ab41338e850c5e14c40d682cc840b188c16a874f10ed07fe3c3842b0f5221da013c2e305b5007e013801f15fe082457e419595fa05dc0ab419383260654239415795fe2854347878714de053c54285b71526055c3dd87c116fa20742cb415795fe28543478a4b091e25cc4b8858b02ae2a943ad8617042a07fa00fc01f16f2009a0e4c391072e2c220d6c8d102a500ae32f8b450aa200aa0c6c903137223ec2a7827e82ff1f742c38a05017e1c7c1e140ab9d063a141ca839d11ad025e55286f90c4626e446a405d858e350c6a78bf10c4a182c0d6401f8aca2bf4002801f00ba05dc0b781730702009c402889d12922a9400f84eb1436105c28b84d710a2035422e405d84ea13ac20b826710fe1eac11c8a7d049a141402e409584ea015420b826710fe1eac11c824d0a0a11dc52d8c9107da28b202ecc4314b60fb41958910803f0014013805d04123b642b98d011cb231fc67682c7135a35ec539880b04ce34e44748ba91c12225c27f8d431e1218940bf86f9000a009c1048ed90ae634044028ac907a20b0450d826702ee135c47a8653146a02ac7368e5900ba38240028d7b18fe15cc67682c71a72350c28b816f02e60e044118bf11c261dd47308a73101623a45d484211c3e26b444b84ff1436009c40284d51dd23c241378e7704f60d24392837116ae) (q (ReplayFast.packedGroup 6 0x21b41ef85b907ce13d403685810be201ec0a382c51021031e1ac80050aca2bf400e89530c32031c37c823b0ff6043c28b878714361fec57e817502ee041c47a890b07b20854084410f84722b8406189470bba1f2c4528107103a10d43e785c903be109a085c17502ee29bc2db8866820f1fec0638a6d114a215a07ac093000a1bec1ac8afd003a18642b287fb12a6099c07a81b515f903d657f8417000e2a943ca811d0d32190c10a87df0faa03d400185810a0a15ba07ac35915fe105c00285650a2e2a940e681cb094e070c37d83d115ce007430c8a1b0ff620743a08147013a10343c3850508e6200c4b285d714a610ac4b082a0813b05dc4e28653013a0e141c3808b120623ec4dc84030c4503be3fd88e281272b2404940e395fa18643af8bc2812703bc57f841701c600142b3801d012603d42b3809301de2bfc0718afd111a020207acae101b9020601380050df6105c3fd801d01021e1c5468359000d020657e89531176286c30c87fb010206242fd89070c1e1d3c31988f3123a198c332866f155e2a6c55587df151e1a7c22a856f145e1fbc24386cf0579024e57e80e3000a159c013801d02ea05dc0b0816f167a05cc1b2809315fa18642b387fb12a61bec523898114be2aa45618bb302fe23c447685a10805024e11d89a9154a223457e801d15d21f543fd821d1436254c4838b13012605fa077c0e3004e0712071c0f5021603d43fd810f000a1bec2b380f506b21fec00e80e304962a342848a69000d038e534868f004e284c0028afd003a159c07a861915ce254c133823d0f0e038c54282a5004a041c077410f94d22bfc2b3800506b22bf455284170df6007430c8953000e047410a86430c8a2a343ef87870a0a293c2b7842b0b02000c084410b8ace00145724109854206e40fe41078a0e0682071c7870d1e07340e584a70df60f441ac856715ce1fec57e89530baa038c04e89eb0f6a07fc102851d18f503d6013800502c2286c2b38173167a05dc0ba83d106b21fec57e801d12a61864071823b135203d457f84170a2e2a9437c8ac314d2293c1238abb1766135c322842b000e213c2d0818d0f1a0e3426584f507be10d207aca1b0d1e2a14537814f0b6e29a4077c7fb15fa1e8c5be859708561ea40ff87510e9620741708a35145e136c47b828081c70f441ac856715ce07342ea8431013a038c53486fb15fa18641ac85670ff6254c003878d0f2a140c52f896f15760e1c32285a11915038e57f8517070e0e140458a6906b22bf455286fb0c32286c2b387fb12a6001c3228795149e2aec458818c81bb1fec1ac8a470e6e001a06ac08b0705030e61e89468133082457e405d80ba258a048cac5146a128a03ac5eb12a1009e2b2802680d3160444c80890705019e44f8612804f0074002857304ce009c033840d0f0e08e403a82df0df62bf447085d50002175c552809880cf01a457f800502e600742b98267003e009c0338417012205dc4d486f915fa2a9404cc081112a203c57e88890c3206441a58b1311e223b404c81070d06252c48d86751432216c0c58ac50f2a17ca04cc95d0b8502560de84f68123087c2ea836515fa1bec40788890c32254c04a81cd0bc6036404840958b3e1f7c3078a390a6e025454d8aab149223b43c1878511a622c40c58594812b020408a880f15fa222430c89530c1e28e429b82a115362aac52488ed0b8e0534469824f0e96062c1eb885b0c8d02461ea809080d301a40334091936e0f12034c20915f9019e0028173003a099c00f807507a60d944db85e701be0c3a013c06715fe00141338027047201d457e820880cf00142b98267004e08e403a840d003e007404a82df053e145c20b8afd0c321bec3c383e1070217543f0842301222a94033808b00d2188c0018afd0a9222741a540698866160c50e869100d102560028267004e08e403a840d0f0e007c2b9801d05be0252033cafd0c320244552808b0322019a04aca150d1e145c57e86190df60e042ea8091000201a4045806792a2175a013c02715fa019c1048afe80d30a4c57e80dd070e2a94045802a80cf2bf400e8005004e099c00f81730702254c3eb8417138a227412387df0b3d00ae57e814f0cde188c2a4881d0f9e2d12013c005029605ec57f401f82de072c11c401d8aca001400e8267004e001400f823b039a00740b78912804f10340618238803f2bf40138aad000a007404c857300d2286c0ba880502ee220c5628abf003e0d844448787043a04d401580670fa603d43f584df012705c42db8b7c80d3001400e826700d200740b5816f089501a620680c30471019e1338a5b14ce154462e40278aca001400e826700d2007c002801d013220140bb8afd1436009c0ba8a0104ce0ee42218aa500cd01a620680c30471019e57e894910a22b62013c027000a007404c880515fa286c00f80d5000a007413380e3004e001400e809515fa252400f8889100a05cc0b7809302ee105c275805504ce0fc41dc806915aa0d944928a5b088618cc03380ef05721d342c0811b07862abc1548ad9032211d442981470f3e29c2071c40d018608e206acaff01aa0fda04cc267012a103404c823881ab25c44f887c51522286c4968abf158a2784403891906262df42fb40c38396015413383f100a20d940718a5b01862a2204cc051072502560b9816f04ce) (ReplayFast.packedGroup 6 0x31fc30c80df07960fcc4128821138a027c23c81470e7a18343a0864f0caa1e7c000874d086a053c4a587130915033e124824d02e605bc4e883a50f8e0f2c1f982f51042271404f86dc819b396417b82e70d662ea42108d4f058e2fac6a18bf1025e398473b827b03460df45ce8373067d02967368afd143614745428ed915060cfc5ab837d1182295c16e80030b7221b42c0807a8073286c0b9816f02ee05d4052801d15fa00e455840a595fe1a3c542896f0af620ac046ca6f01a500e650d8afd02ee05d426b80cd02de05cc06a847104620e941ea83e701ba19e401c83c10516214455289c5104a021422189591362270c3308581073211a201cc00502de05cc066801d02ea05dc50d80d309ae03542b68d01146a28bc301847109aa3ba476c8ced1a72396418c83e71e122cf46bd8e1f0dfa13fc29a80cf028a00e467682f705ce0cdc4748ba91a861354774829f074a0f547368afd1d2e023464780a4811b1c0c541872504660c2c11685cb1e022d5c1be88c1010614ec14782f5011a06ea067cced066e0bdc17383190d662ea41a9403980722b3406740ef9d063a1464788ff120a02940fd8a1e81bb05bc18283a3136d0356002816f02e60f5411d89d1060a2eec4db40d387aa2da42b689d1060a0b641d040cd843e08941ea817302de0e943e389d1060a26dc412808501a6033204ec78715fa1a3c537869b029e16dc580890b013a15243e78450818f0bb41bc40c381161d3c469409d8f0e092c2cb87a90401026622f8336803f1e1c125876c803b159400e809d003e27e44028a1b018602640e681cb003e244a061c17502ee220a04ec01f159227e204cc0050472099a00ec565003902062e58d1314ba06ba037c78d0f2a2c2a015c691089e03543374027852e271200ec0050056007411c8266803b0204013802b02ee058459e806f0102009c00e8afd1112253400f84eb082e026421487df048d026657e8aa5013101be57f8a1515fe1a3c57e8889003a001411d89a915da273c552834b0ebe01ba04cc16f02e60d94002802b047609241268b3d02c226a40408afd003a1864013894d15b21f7c444875f0696241c0bb8895003e13ac4028a1b0012026410e83cf09be1a240b886f50dbe16dc144841103c208344ce89690f2a2afc0b64099882e0f5416983c507de0fa4410847d0a3e0c5c19c8b1881032bf4013889d000a00ac5728afd003a1864002802b0476092c1e88359004e253400f84eb02ea05dc50d8157013a145c55286f900060f643af8081100a23d2040c78708560422015c01d004e1bec04c88050056286c4968afd11122534040402b86b2030c57f801f0056014c17285d480572bf4013889d004e030c57f81c315fa2a9400e875f003e00ac30c86fb09d6099c34a81470e820f4440e80030139030e0138afd0411027657e84170a2e2a94404834b0fbe115c2c0842c8133072c0e68149003d0206552834b120e22f445c88bf11620542015c1cd138a05cc0e5801f102a0d94015802704122bf2015c89315fd009e4fc801f95fa00744a9801f0b0a186429e84f2803f007c0028572803f02040138afd005622240778565003d00ae040802714361fec04c886d0b7220dc487801d004e020457e80990b8e1fec43681f50faa286c2dc883707be13d44a987b5145e00ac2b28005003a031c57e809112a608ec498892b11860074002835904ce08e40ca8517051a027204ccafd010222742b2801e812718ec4c9401f800a0204049802b003a2bf4048861914361fec4a9823b003e0264040401f95fe105c55281910ebe031c40e80c30472007c0ba817702e625a4329838114a60b043aa88cb01b9031e37b86f516fa175c2e4854a8057007457e8081012600ac44a888b0c76245a015c0c715fe105c01381c30df62bf400e86190102286c3fd89530a2e00ac00185c70f6a21b41ef85b907ce07d427a8837126624c4495818b020e228446d806d0e82160407a4107945e2bfc28b86fb15fa02441ac809c8057020457e889d005503d60a385f0813b2bf430c8aa5070e0d2c3a1878d191500ae01580c70102024c00287ab15fe070c37d8afd003a18643fd895306b22a940c8834b01861d7c321840d103a1f7c1268741028e145c20b8a1b0a0a11cc2b784e912ca13b441081d90d76175c1ca895d10d22cac51b402b818e2bfc28b84170386009c0e681cb0df6007457e80810122286c04987fb02ea05dc0b98969138a194c1c08297154a027457e889f070e18641e88921121e0e144c986010116074c0ec802b0c1a1d043c187850e9a168c6458211168902764e2817515fa18644a983d10696190c04e8c8681bb2bf430c8aaf078e0d2c3af878d0f25031e040820915f902060028565003a031c07a8aff082e020406e80050aca020411d87870126031c1bf8afd003a186450d895302ea05dc2228a35026a2aa206ecae101b9020607a8aff15fa031c2b2808103861bec01380c701de024c1bf8afd003a18643fd895302ea05dc2228653146a2aa409c878d0bc90206446808081eb031c01381c4818f2bf400e8619000a15940138a1b01261fec4a9835907a2031c57e801d0c32024c4a981cb039a129c07a8aa5020d031e11d8787018e00142b2823b150a2a4c50d87fb021e05640858ae4821f06d457e40c795fe105c28b828d154a031c00185c70f6a)))) (q (q (ReplayFast.packedGroup 6 0x16ec03e8821108a04b415188388213042400283d1021615a439b80d90e760eec12e8aa4822322944518b3b10ad043e12f8673050d042e50d801d0b361aec35a846709fa2a92084c4d51dd239b457e801d154a16a427e8ed9015a229445185d71a72041e70480051af633b417b86251a9e08dc26382e70d662ea444b84ff1d2e286c00e859b0ad2032c10d8d4308422fc41a0410384be036406940f596ae39841be8e7704a503c626a8ee91cda2bf4210826f15061c940978e611cee09ec1be8b571e0208bc2b5822d0ba605e476e8a6500d60b74443812681bf33b419b40d9837e2c9a06bc6bd06620c941de408f828a07bc5208a3f0fbe1604123808e81a719cc5e740cf8f9a295c05584e9007a160423d40cb99da0cda052cafd154a1f6c53f8e591c1233b417b86251a9e08dc26382e70d662ea444b84ff1a023c243fd8abb158613547748e6d084209bc05280cd13d631fc4a9861910fa1ed440e87430caa1e343a3409795fa0074552809701932b2444e84fc81330f2c5af8b40812f2bf400e87fb012e15b40088afd00020232008c011002e0b644e84097954a1be427e8af3114a228c4d78856811b286c00e8aa5000a099c16f82870562025c2b4856d09fa02342cd40978562286c1e88239047a01c41268249012e147454281e3034a0c0c1e48b5f0779025e494835d08ce0c1c1e58b410d7616dc1f98a6f01ad023635d846680ff13d414f8aff0d1e2a14497406d874a029c60d4061913a2b244bc82fa807f384c0b48e2706ee39845d08602806f2bf455284c4805f0f9436e40279a861c0c5f88a8302d20cea000c0270002286c0bb8175100a135c4288afd113a252459e8aa51012190c22183b8804f007457e8ab10002009c2af8557076e0ed40368a1b02ee00044028175003a2b24441814515fa22744a483d109ae28d451783e704ca2bfc1608173167a05bc37c8aa5005e24a43c081f7006e01fc4e282970cba0e1c03087df0f0600fa036c01d1592201457e889d07a23964002817714360b040ba84d7145e28d40358ced05ee340406e82d71016180c70f8e6d1106099457f84d51dd23b647848d7b1a9e272435986250df22a9437e8ba9129e1e0427f87031a72350c5f8808311820d243928233061608b42e58f0116ae0dc473b8e61025e06ac14f888516aa01b406a8b82807f322c6444027803a2bf45588001004e05dc000817514f200fa013c08d143605dc4028175003a2b244418145167a2bf444e816f02e60e944a483d109ae0f9c1328aff0df22a944a78781006e00bc0f781f71352018403f8026811b39643018e1f19da0bdc0028175003a34040bb80dd05ae202c11a8d7b1c12131c37e84ff1436201426b8a35145e2b24441826515fe13547748ed905823c243598ba9084234e4021406b991e15e416e86e910b1018657e8aff07fe0e1c045842f012d00be57e8aa5113a11cc23d87df101200ba021ce6d04de18946a78afd1a862fc40978e611cee09ec02283490d3a0cfc5aa8b5717060dc44d18578807f05dc0ba801d1592099457f829f02de05cc1d2880515fa22744a483d10df22a944a78781110a144437583c5138a02c42cf87df10120fcc57e8aa502de05cc1d283d5167a147452885fd110a00bc1fd865f020603c41ce8a26807320ac046400399da0bdc04c40018ff639b457e80051d2e286c0ba8f0902e605bc0bb8ced05ee00746bd84d7007238240008aff1dae1a3c0e28a8512de2da433482191cb215b456182630f7a2f3c19b8e1f1016180c51982351a02131c29a86fd09fe000c3818a831a72350c4748ba9084223041be8b57067e1cc424a82330a760d0c116812f0b96398473b817c80073a0c7428c8f120a080a000c01d00022bf4558400187a205bc0b983a5143605dc0ba84d707ce2bf451980011026215442882e50782157c2ab8231044a27145528825010a110c4d8866100d60e640658059020211a2000ca1b000a05dc0ba801d09ae28cc26a8ee91a02180c72c80391c1239b474b8f0919da0bdc6bd8e1f000215b45b48ed901ba0b5c4058235098e1bf427f8d39073500060028001047605cc0b789d1143605dc0ba84d714660f9c001814501a6239a001cafd003a2a943128005000208ec37d816f02e60e941e88a7713a21f1c70f8a1b02ee05d426b8a3309aa3ba468086031cb200e470483e71cda3a5c7848ced05ee35ec6a7800b098e1bf427f8061002a34e40e782e703aa0744359804305962ea4210826f019a31fc30c80d907e6033c0a3873d0c1a1d0432a874d086a000c01f80c880c339643018e1f007238240028d7b0c4a05d400e8d011a9e002c26386fd09fe000411d816f02e60e943e38a1b02ee135c51984d51dd20f447368e971e1233b417b89c500c234e417386b31752108413780cd18fe036406540819c3e39647048e6d15fa353c312800b098e1bf427f86b317521084137837715063984392812f04662fc41858b9f010208b206ecced0a6903566898d1514ba06ec0db81c881a707bc41740cf813e20bc23c80b70a65000650d817702ea135c51983e7019e2bf400e8aa50df2189472c86031c3e00e470480051af633b417b8d3905ce08d426386fd09fe087c124824d0f0e05bc0b983a507a229dc4e887c7143605dc0ba84d7146613547748d0107ce39b474b8f090d662ea4210826f019a) (q (ReplayFast.packedGroup 6 0xb4003800f055a0d6c042801506b60bd200ac3d109aa3ba47368afd003a1be45588aa50b520b4472c84fd1db2275c056889d1146175c69c8106800f007456480050ada2bf40078015002600040068c4b15620f441ad83bf010a26c405885511cb22f3c67682f71a720b9c35982351af62ea41a883b109fe387c09b86f10c4a353c74b87371cda180c003853d10861f7401283e310da168c28a81ad18fe015c136870312c62b9443f83f3058e3404031824d049216746a180eb09323b645f880ed1506020c06a8c6d11820ca4607837d0d42385452182a706de398473b8a651dba0afc4a086a90041001e50d801d159200142b68afd001e00540098001001a312c55883d106b60efc2a88085136204dc5e786f11a723a5c39b8abb15860ab477484d5000e286c00e8afd156226c437883d1060e14442fe830505fa146428d89291146175c40183a107a20efc0588afd0f0e103c12483d1077e0fcc04c809511ad001e00380ad114629342eb8803002227b443f801d15fa02b47368ab11cb233b417b82e70d6608d40028d7b17520d441d884ff084209bc2a88aa50c4a10ac68080cd18fe1ed4070826707ba006c1884007803a2bf45588e5919da0bdc17386b3046a00146bd8ba906a20ec427f8aa515923a5c000856d0e6e2aec5618a75000e2a141368ed9047a1e1c05289ed13f603c406f8c08804308bc03e401b828e1832008ce6d1cb233b417b82e70d6608d40028d7b17520d441d884ff084209bc3128afd003a1684680806b019a230463f837d0c3221fc1b9809d066a0cfa007cafd003a0084550803300f6008457e801d000a00042b680610206008457e801d000a00042b687371516396467682f700f6097c69c82e7046a35ec0308b2714661fec0088e09098e180c70f86fd09fe13542938e971cda189429e81ed004a058c00d8c7f10da168c4b182c718da14c42ce8957009a1c0c76c8ba910f62a0c210812f118239841be8e77054e299476e82bf128208bc1a1822d0b963c2405689fb001d00ce27e88a51146175c5198a0a805b2a8427e88a3114a175c5198a0a8023004449f88e70066013c016407d86863bf42e9822c80f700740108afd00c215b403d82e5022d01ee0008afd003a008403080050ada1cdc545853d004a01ec008808c80f7286c26a8d3910fe09241268ae518fe0f446bd804713f6003c1ae846704b22d441e585b70e7612a41f98a6f0d25003e27187fb14360004002801d00422bf4030853d004a21fc3c38ae504ce1f745198aa115d6054c5428051001e050403887fb143628cc188819f00ae242422c84050586140415a84a91659014657e873b13a21b0c0278c3f031d011e72c8ced05ee0b1c40588e91752350c5f88e09033204bc7308e6d1cee09ec4e486d509fe09bc57e80611d2e0df41b98a1b0a7a18946a78f0904a21aec680846717d62bac0d18a8505923b641198edd06860afc4a08300804b2bf43ee810d03d2107c10d858480432bf400e8ab115fa00740108ac9113a13f45524021812e396457e800102120014000856d012e0f4472c802101b200941338005000215b44fd81a90562286c57e8239047a01c4124804706ba119c12c85b7095229bc2298098808f001400e856d047a1e1c7048d7b19da0bdc69c82e7046a131c06c86b31752225c27f89fb13da2bf43fd8abb15863a5c50d83d112522a1476c80df1a862fc406b80f0804b00740028d390282000439b82671cb238246bd8ced05ee0b9c11a84c70d662ea444b84ff0c4a3404784856d1d2e286c26a8ee91cda2bf411e878701ae0294210835d114a228c13783bb077e175c066880318fe03841884021812e1fec00280010ada0f4472c8afd0042097c59380250e7609644f689d10d860d74023808e804b0004002856d0a4e1e1c12f8d39164e05143fd87371d2e286c57e8f0901a6009470480051af633b417b82e7046a131c3018e1f0dfa13fc0a2825f003a15b426a8ee91cda00045428ed9019623a45d4842104de2a0c19f8b5706fa230406781ee804b01441ae88a511460eec53b85d709ae200c485840f0b4a269c01e83110dde009421a8287056a027c2c086dc80a32bf400e89288043025c3fd8001003a15b439b8a1b1cb22bf4552807d0e7609644f689fb06ba1f6c28e8a8504ce001439d89d1008e09641ab835d15fa1b0c28081a91d2e0f4400e8239047a073c3c3824903aa074409882b7059600840638b350ab601442dd8821048e211403d40219c1200146bd8ced05ee18946a78237098e34e417386b31752225c27f8ed915fa007455284d51dd239b443e842104de2a0c39280b7027604b413589c7118200841be846b16ae3c04117856b045a174c0bc8edd14ca39dc730812f17e2350c68088c8816f138c57e8aa5059e031429980b708f2255402787df0182091c502407d84ce007404b8d011e1238240028d7b19da0bdc3128d4f046e131c57e8aa50ff600042b687371d2e286c1e88e5909aa3ba4736823d1a721e1c17386b31752225c27f807d06ba22944518a4d04360eec53b83bf0bae10ac210880304de033463f861901c206841888459028e1cf43068655086901f600e80050ada000411c81cf03aa04c411e8249049a1e1c69c809715fa2a943fd87371d2e286c1e88d7b0fb602942758077179e2cd41de86c300a2056c02983ef048e) (ReplayFast.packedGroup 6 0x286c72c84d512de3b647748985130600043fd8027002a202c6808a010d6603742eb8ba90c2e225c34c84ff1a72010c74b89490c861f7c422804512ba019c048892704ce1c5c3a1874100de051c0cf84790a9a079a022c2e509d60f44133805507e200840728b99050e01dc38f80bd02b5010e3128d4f1cda2bf46a18bf11c26066413783771506398439285d104662d541858b83045a17a447785cb0a622b0201ac00f05ca2bbc000802080531214034402184ce1c1200acafd154a215442882471399003e00e8afd000e0014007856909c627a44fa84250066227474b8d390059003e3018e1f003a2bf45588e59000e33b417b80051af63c2468080dd05ae202c4e486b30dfa2ea427f800f113a008a007c01d15fa2ac472c86031c3e00146bd8ced05ee001c5d98d0101ba0b5c4e486fd09fe202c3598ba91e122a944bc84d512de3b6477489831cda24a4007855f0aae0084002800f0aae157c00e8afd12522a940038bb30df22ac43c08e590c06387c6bd8ced05ee340406e82d713921bf427f880b0d662ea478483d112f213544b78ed91dd22614000807f006a041430b86991a72005474b83af076a2524442811d01ce00dc1ce83950c6e1f7c07b81a708b600a413382df050e09240388242806b00142ab855f003a2a0457e8ab11cb2180c70f8d7b19da0bdc5d98d0101ba0b5c4e486fd09fe202c3598ba91e121fec50d86251a9e25e426a896f1db23ba44c18e6d061a175c22286531a7228d46a1806b17e21c0c0b488c106921c94119830b045a172c7808b5706fa0dc474b8e77075e0ed40498e6101d222140d580d50b990086210808104de3a5c1da801b0bae185c08e8d39004100ce00e8afd000e009c3fd8a1b1562396455286f9176625bc4bc80051cda000467682f71af61e0469c82e70d662ea42108d4317e204bc7308e7704f600b474b894910fa00d41868093068a2bf477484d51cda180c70f8ced05ee353c3128237000a35ec70484c70dfa13fc17386b3175210841378ed906921c9400e85b710fe1e1c0b886db0db206cc348868706e22d5c780822f061608b42e981791dba0bac350869d16aa2e0c2f48033103500d657e801d129225e477484d51cda2ac472c86031c3e33b417b8d4f0c4a08dc0028d7b1c12131c37e84ff05ce1acc5d4842104de25bc76c80271a862fc40978e611cee09ec1a4872512522ecc000803718da1f7c01a8afd0c2e2a943fd894910fa29fc50d86f900ce02440c087b501c61e3438b87190f6600240218740806b34047048e1f09aa3ba4736801d000a35ec63f835f12c6026c5aa869d0d4219f45ab8f01045e0c2c11685d302f200d476e404395321f9a01ac2eb032e17a41354033856a271a016c9791dd213547368afd156239643018e1f19da0bdc6a78625046e35ec70484c70dfa13fc17386b317521084137896f1db2009c6a18bf1025e398473b827b06921c945d9837d16ae3c04117830b045a174c0bc8edd0346340406e402799da0cda011ce97003a2bf45588e5912f213544b78ed91dd22ecc0028d7b1a720052010c6251a9e350c5f8812f1cc239dc13d83490e4a08cc185822d0b963c045ab83710cfa3a0c35080d500e5006e7368afd156239643018e1f19da0bdc4e486fd09fe202c3598ba9084209bc5408f090ff6286c22286531a7228d46a1806b17e223040978034802b387c3128d4f1cda350c5f8816904de0ddc5418e610e4a06ac1198b5506160e2c5c1400f803a2bf44948aa5000e2ecc37c8ab10f0239643018e1f000a35ec67682f71a02037416b89c90dfa13fc40586b317523c241e886251a9e25e426a896f1db23ba44c18e6d0036007457e892915022a940038bb30df22ac43c08e590c06387c0028d7b19da0bdc68080dd05ae272437e84ff10161acc5d48f0914360f443128d4f12f213544b78ed91dd226144c18e6d000201fc01081050c2e1a6401183571a72350c5f8816904de005474b83ab18da003c04580890452254455980bf15ca0b7c27c8287009201c42c081a4801f0e0c38f88fb073e06ec5c18b551c2a290c7308e7704f601141a4833f16ae0dc4007895d00ce024443487170e361c6441887410dae07842cc40159cb2350c5f881691c3e18946a78e6d002a0ddc1c1871f1cc20e7c111402395fa2a9430b86990df21e0472c8e1f19da0bdc16b89c90dfa13fc40586b3175218946a78e6d070a29dc4428d39011608541cc8d4308d62fc45c1816916aa38545218e6106ee39dc74b827b008a2544636800e80432a0457e8ab11cb2180c70f8ced05ee2ecc68080dd05ae272437e84ff10161acc5d48f090ff6286c4b78ed912f23ba44c18e6d061a175c22286531a7228d46a1806b17e21c0c0b488c106920cfc5ab837d06e23a5c73b80931cc231fc636805c8037108401085d70c2e1a6400d8e97129208540118afd18da007437c86251a9e39b40028d7b0116254469c835f1a862d545f88e150d3a290c7308e7704f60112011c71f08d62e7c5f8812f1cc239dc13d80450d3a2d5469c8b82804300146bd8ced05ee340416b880b0d662ea400e8afd156239642108a810c06387c4e486fd09fe3c243fd84450ca634e451a8042803739b413783771506398419f812f16ae2fc41be8b9f118217a4011826a802b0dac69c8e83004d003e63f89630651001e0038afd003a))) (q (q (ReplayFast.packedGroup 6 0x292c105801b058a007a00dc001130e00745428a4b0d2e00142b68ac9114e21c425980a10ff62854347801b02de05cc21b843905f20bcc01c4023803a2a144948afc802f05cc4e283a50dd5004650a8a850d1e2b2474b8abb158615b47748001130e3bec46c89a1082a106c21f84411e12005c12f8b3d0046229c413820b0ff60e1c0c18d390f8e21942a88afd114a175c0084023803a2a144948afc802f000450a898711b2110420c843f150a00142b68017114e209c37589c507a2001a00bc01d150a24a457e4007847a0e1404589748003001c57f801d000225bc54286f905a22bf2000c02315fa001c57f8a850d1e2e2410580050ada000439b8a1512de086432588a50bae005a011c01d000e2bfc5428afd1251007e50a823d003625d40ac85d68037007c11e4017803e21fa006cac9033614f451981050d76205a004caa50191001e0038009001a00140008979002e13ac0a2825f07a20b9400d82ad021e03640df855f0aae090c0f2803d0492008a00dc7fb000a097c4c18001061a175c15288e704861e1c0f283250035008e196831f066211e401785810202104a00dc25f143616dc04981e50db20cc4348813f0c35005e2758935028a097c02d826118be03cc054811b053214bc29181eb0362235c12140139c3e39b401f400d8012001457e8001001a229c44e80130ad20abc12c80d903821cea009c01d000e2ecc3fd8a1b12f2260c57e800d114a175c276898508ce16dc44e8e9714a202b44538ced05ee0014000800904be34e41738d7b004e1b144748ba907622ac472c84ff07a21be43128d431c3e051426a896f1db23ba473684450ca6340451a85a501de03743818a830e4a08cc185822d0b963c045ab837d1182020c43d853b11de1884636801312a6046421a80c30e89004e63f89630099003657e8aa50ff6001c4bc8009028a001412f8001001a15a415789e901b207040f7873b14821b0c3ef808f048e054a006c01d15fa24a4552800717661be4558878119da0bdc0028001001234e41738d7b004e1b144748ba90762396427f83d10c4a1fec6a1897909aa25bc76c8ee9130a260c7368f091a02037400681050c2e1a640118afd003a2a945588e591252003430b8699000e2ecc37c878107a225e40048145000a097c4b7800100fe005c00e8afd156201fc5528e59125200340038bb30df21e043fd8a1b12f2002400086810fbe069c57e8617154a254c10a869907a21be40a2800504be0b7c05a801311ce048c09f82430d221e1c124801b07ce13743da881d0cde022c1c1839d072a312200dc691134e00f40b38507113220740154017802e0b7c74b8013129203640df801b0abe155c1d783b5048613741ba805f110a256c184839d072a2f1a00bc01d15fa2ac45528e5912520034156800717663c2437c878119da0bdc0028001001234e41738d7b004e1b144748ba9076213fc31287fb1436387c4bc84d512de3b647748e6d18fe258c16f802909ba13a42768013002e1ccc055870315061c94119830b045a172c7808b5706fa2304041887b18da0132014c00505be258c63f83d11cb2097c69c814509aa3b647368ced003a35ec01e804b037e048c135870315061c94119830b045a172c7808b5706fa2304041887b18da0132011c39b08423a5c137894918da0854011895d030208a440d871f0a7604bc7308e7704f60d243928233061608b42e58f0116ae0dc452b802907ce137427487b5015601642984029828a021c07c402399da31fc4b1804d10f604bc7308e7704f60d243928233061608b42e58f0116ae0dc433e8e830d420e643d6869c803700f4014816680270ab457e828700da069c3ef8036801b00740038afd1766340406e8f09150229fc67682f7000a0004004825f1a720b9c6bd80270d8a23a45d483b109fe1fec50d8d431c3e25e40a284d512de3b6477489831cda0c342eb84ed088a194c51a85a500d61c0c006853b02d223041a4872504660c2c11685cb1e022d5c1be83711d2e39dc0498e6118fe31b44b184f1035500364d188ef01b62982004c007130a260c5d9800100120ab41ad830d0bae2cec00d800d0ad207c2006ca1b09da16dc00e8afd15620d6c04289b1154a1be40028a01001a1de42af855700261864133805506221cf432786550f3d004e62f80f3001e099c0318397048613bc586400d95fa00745528a1b0b6e2ac4042835b0026003437c878112521bac53f8a810bfa13d414e85db10720954138800f0c3201bc10987cb0e861c543888200803700740038bb31436261400482ad1676260c2eb84ed15fa0214009800d000a006c2b489e9084a00cc69c889d1d2e00b200dc01d15fa2ac472c8e1f0c0600146bd8ced05ee009c4e486fd09fe202c3598ba90df225e426a896f1db23ba45d98f091a02037401185fd0035008e4a78022801f099c02a83f11731002650d801d15fa2ac455286f9000e2ecc000800f006a15a417489f50ef21e04494804900ba008457e86170ef20b942758aa50df20a1c02986c30d32067410a804512a20604004405d87a22d32024c035001e001c172830d054a0a1c0a084e080131c640044035800e2bf400782e5130a000401a8467054a0a1c0104035803a2bf44948a8114fe2a940038bb30df22ac43c08f0919da0bdc6a78625046e00146bd80351c12131c4bc800f09d6) (ReplayFast.packedGroup 6 0x1be4000824b02c2286c222800f0bae1b3434086370c3201d44228229007623e2006c00b003a1be4008800d0006004c4538b4880270074000800300161d9457e8aa503ae1fec011898305ca058400a84450bae0ab4143802080232bfc2bb8afc801b007400183250022261c19186f900162bf42bb8ed9154a000400281d71e1213541728765001a38241e88e971cb213ac77486251a9e092c0b084a51af61b0468082371192131c40586b31752225c27f80170ef2155c2af8c6d091a11e469c814100860e8409081850025005e00080030016075c19280111306261c1918afd154a0f4427586f90496058400a8781088a175c156861700ee06740af81410d7a061c23c8269045615d424640138c320672008c01d00162bf455280030002075c3fd8022801b0f4437c803b05a62bf42bb8aa515fe134414f80bb02ca0c7430d8b430629002e00280010ada25f2001c003001628cc00e8aa312f21be40088af30ff62b5c50d800d04b1004600080050ada25f2005c01d00162ac457e400b802e007437c801100162bf2008caff0aee2bf2005ce59002200146bd801d002e000400187fb00362a943608d01094a232440586b31752108437c85771db2001c3018e1f0c4a353c0058e09098e1bf427f8f0909aa3ba4736826f002622743c0801f076a02bc0138a1b0002058452b85b10ec2044c2988024804f23041a4872504660c2c11685cb1e022d5c1b88e771cc204bc5f88d391a85004e72c86031c3e18946a7801d000a006c680800b1af6382426386fd09fe3b6478484d51dd23a5c0098bf11a72350a012c2670575008e50d89ff09fa1ad4088401180222bf200dc5691335004672c80051af60a7c00084d1003a1be400b85771a72000c3fd80070266340419386b31752129436088c91a862fc40b48f091db2180c70f83190dfa13fc1e8803b017604a426a8ee91cda004413785570abe006c0b08e831d0a295c13580b9072a01041a682570031006e46083490e4a08cc185822d0b963c045ab837d1d2e0ed44a7888508c202cc1074017800a00042b6897c80070014001801712f228cc3ff800115ae25da00bc01d002e2ac457e40178006007437c801715fe15dc57e4017802e006c00e80030df215dc57e401b9db2006c1db8e97000a39643018e1f1c1235ec3128d4f003a12d4680800b098e1bf427f84d51e123ba40018001094a1b04464880b0d662ea40098bf11a72350a00bc0010496006c2ab855f0006008c14f84d107c2005a011c01d0df215dc57e401f800a00044be401b800a00044be4017842e12340924011800200144be4003800a00042b6897c800300740008afd156100063fd8011000600044c3801d14662b5c25984b1130e1be45518af310e2018457e401180222b242b6800507a2204c1ad800101462714133823900f22ae2008c00315fa1f7455080050022097c5198ac90ada000450d801702ea12cc25689fb04b22d3c29380d906ba01943c38050802f286c0018afd003a2a84008825f0ada00044c38251058a1aec35a87730e72119c0e08a75150a2bfc3ce804f05fd0046002801d00062b242b6853d004a31fc57e800100222bfc50d82671466261c6bd84631df2105420d84d7058a0bfc69c8057009e011c20283a50bcd00465198ac90ada2a1434d8aeb114e229443885d70966164a001c01d0002000c3fd8afd000f1be44c38577154a2bfc27e8415114a228c42b4003803a15b4564800307a2204c1ad8afd043600044948a8515fe106c55c40038006007457e8ab08007004472c8ced05ee001400e856d159200040038aff002e08d426a84151db2387c74b8abb15863ba44c38d7b15fa39b445288a30bae34e400d8003159215b40008011114e001c57f841b10ca029a00dce091436180c26386fd09fe006c5d4833711d1000e00e801115fa229445185d71cda396467682f7000a15b45648001000e2bfc00b823509aa105476c8e9715762b0c77489871af6007c50d8e590632001c57f8011076213fc000841515fa229445184d51db23ba400089870bae0074002856d15921fec6808d7b19da0bdc69c82e70d662ea42d08e6d15fa39647848e9715762b0c0018d4317e205a41378a83067e2d5c1be88c100d5007e3598e091752286c26383b1003d005e17b8d3905cd0046008801d12522bf2008c001000e2bfc20a8f0909aa106476c8ee9002234e400b801d000a15b456482c51896340474b8d7b00460b7a008c001000e2bfc28e84151e12135420d8ed91dd234e472c8ced05ee0b9c3598d4f0c4a08dc0028d7b17520d441d884ff003a2b2474b856d1cda009c564856d00fe00441d282de804f1084065826f1a862a0c5f8833f025e03d2011ce6d19da0bdc17382351cb2387c70480cb0c06131c4748d430dfa2ea427f842104de2a0c19f8b5706fa23041298e831d0a295c73b83990376398409785350a75007e27f801a802f33b417b8005003a2b242b68d3905ce08d4000800715fe286c72c84d5082a3b6470f8e9715762b0c77489871af62bf4736801f000a15b4000800715fe147420c841b00fe005c62582de803f382430184c70dfa13fc065896b00373c2421087fb04de1684541806b067500463758864800f1cdc1338011150a1a3c0028ac90ada00044c38023114e209c43880a100360f4420d843f0882005c003401b8d2e)) (q (ReplayFast.packedGroup 3 0x35ec0f781dd15622a94003815d1cb21b0446486c511d21bf45d484ff00161084137800d0006097c000824b02c20d52006c26b11820d243928233061608b42e58f0116ae0df474b889d0f0200c41bd400b828a1f341e8825f0496058401d893f053e02ec437800b0112034419980fd01f63122005cc6101fe0062004c0050006097c000856d1121000e001801d15fa0024551897900160004002856d12f9002e27e84710ef1002600e800915622bf2004c00d00122bfc1048afc80132bf400e8aa500161be4006889d0f0200244c3857700060004275801f03ae0ed40578afd003e0ed400e8003113a00540048983101e) (ReplayFast.packedGroup 2 0x2bdc5788af5003a000457f896f150a002437c82d115f9000600389790002000c00280090d0a1fec5198ad6800f0014001825f0002092c0b08243000e1d9417288e6800f0f440018001000a058469c8abd1a020c9c3fd8603003a1be40048afd0aee3b647368e1f09aa3ba412f824b048606fc3428f09094a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x808000000a000008060001000000000000080086000000810000084000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x808000000a000008060001000000000000080086000000810000084000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x808000000a000008060001000000000000080086000000810000084000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 31, 52, 59, 85, 86, 91, 103, 156, 173, 174, 183, 205, 207, 235, 243] 0x808000000a000008060001000000000000080086000000810000084000000 hsat ?_ (by rfl)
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
