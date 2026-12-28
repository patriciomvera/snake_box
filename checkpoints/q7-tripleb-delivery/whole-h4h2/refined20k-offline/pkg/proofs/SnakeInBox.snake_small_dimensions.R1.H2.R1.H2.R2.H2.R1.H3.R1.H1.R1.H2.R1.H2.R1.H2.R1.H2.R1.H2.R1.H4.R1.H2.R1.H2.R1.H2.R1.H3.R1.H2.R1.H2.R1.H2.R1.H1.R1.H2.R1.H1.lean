import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1e61d439863) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xd4da2246)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x620bc1682b)) (.fork (leaf 0x17627c4d893) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x10760740c)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x15269d28e))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xeddd4254)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0xb5563234)) (leaf 0x16e2bc53827)) (.fork (.fork (leaf 0xee19c31827) (leaf 0x11fe38270)) (leaf 0x1b235c4b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1f63dc79873)) (.fork (leaf 0x1021e43a839) (leaf 0x146685508))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xe0dba372)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x17a2d44e895)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x111e1c436)) (leaf 0x1c234467851)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x16a2744c895) (leaf 0x160eba296))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xfc5f13e0)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x11f88e)) (leaf 0x1622b45282d)) (.fork (.fork (leaf 0xe21b43282d) (leaf 0x12fe5827a)) (leaf 0x1be33c4f85f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 10 4 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 24 7 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 17 5 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(inc h 1 4 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(inc h 31 7 (by decide))⟩,(up h 107 [108, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(prev h 13 7 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 27 7 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 21 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 86 [88, 82, 22] (by decide))⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(inc h 36 4 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1e23bc758cf)) (.fork (leaf 0xf21dc39857) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xd212422809) (leaf 0xdbdb035e)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xba16c2a853)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x153876))) (.fork (.fork (leaf 0x10aa13) (leaf 0x10d613266)) (leaf 0x19e32c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x2023fc7b8df)) (.fork (leaf 0x14224447889) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xf55e3258)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x11d80a)) (leaf 0x1d62bc568ab)) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x13b846)) (leaf 0x1c23646a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x14624c41803) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xc214426849) (leaf 0xe6dc6250)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1ea3cc5a8b3)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x117e2826c)) (leaf 0x1ba35462855)))) (.fork (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x13a2540e815)) (.fork (leaf 0x13225c4a889) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x1025fd260)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x1021041f83d) (leaf 0xcd593242)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0xfe1bc3382f) (leaf 0x136e6627e)) (leaf 0x3d0760e81ca38862064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 12 4 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 26 5 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 19 6 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 15 5 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 29 5 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 23 4 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 30, 64] (by decide)),(inc h 8 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 55 [51, 63, 23] (by decide)),(inc h 38 4 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0xf21d439855) (leaf 0x13e675282))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xd85a9248)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x20230440841)) (.fork (leaf 0x1ba2844e88d) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x10a60d418)) (leaf 0x1a233c658c7)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x19e27c4888f) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xf15db256)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xb956b236)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x13a844)) (leaf 0x1b235c6a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x14968b288))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xe3dc037e)) (leaf 0x1ee2e45b8a7))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1da394568a5)) (.fork (leaf 0x1822844f891) (leaf 0x2b7))) (.fork (.fork (leaf 0xda1a432845) (leaf 0x114e22442)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x15222414809)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xff5f725e)) (leaf 0x2023045f8b9))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x120890)) (leaf 0x1da2f45682d)) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x133e6027c)) (leaf 0x1da39462865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 11 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(prev h 25 6 (by decide))⟩,(up h 103 [104, 101, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 18 5 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 2 5 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(prev h 14 6 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(prev h 28 6 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 22 5 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(inc h 37 5 (by decide))⟩,(up h 114 [118, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x114a27)) (.fork (leaf 0xfe1dc33837) (leaf 0x144681286))) (.fork (.fork (leaf 0xba1342280d) (leaf 0xdedb624c)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x2023c440871)) (.fork (leaf 0x1be2fc4f89b) (leaf 0x15587a))) (.fork (.fork (leaf 0xce19431823) (leaf 0x10fe18268)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x5b036)) (.fork (leaf 0x1a625449883) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xf95eb25a)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x11e88c)) (leaf 0x1d62ec578ab)) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x13c8c8)) (leaf 0x1fa3746a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1922a444809) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xe9dcc252)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0xb155b2b4)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xd219c31847) (leaf 0x11be3026e)) (leaf 0x3d06e0d81aa34862094)))) (.fork (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1b22e44c889) (leaf 0x14e86c))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x131832)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0xd159b244)) (leaf 0x3b85f0b015e2a85308e)) (.fork (.fork (leaf 0x1021c43786d) (leaf 0x140850)) (leaf 0x1f63b4758cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(inc h 13 3 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 79 [77, 95, 111] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 27 3 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(inc h 20 7 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 16 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(prev h 0 3 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(inc h 30 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 9 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 117 [118, 125, 101] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1e61cc31833) (leaf 0x1418d2))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xd65a5348)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ba2744d88d) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x10960b414)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x2023e47b8d9)) (.fork (leaf 0x15a2744888d) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x12b826)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x11b806)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x121e3c272)) (leaf 0x1ee35c63857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x1f63cc59873)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x148689288))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xe2dbe37a)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1be35c4f897)) (.fork (leaf 0x1c22844f89d) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x113e2043e)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x14620c11803)) (.fork (leaf 0x16a2744a815) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x12f8ae)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xc758730c)) (leaf 0x1da2c45682d)) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0x13e8cc)) (leaf 0x1ea3a4728c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(prev h 10 7 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 25 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 32 4 (by decide))⟩,(up h 107 [99, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(prev h 14 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 28 4 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(prev h 6 5 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 114 [116, 122, 98] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1fe3bc758af)) (.fork (leaf 0xee1cc33857) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xdcdb2362)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x20238440861)) (.fork (leaf 0x17e2844f88f) (leaf 0x154878))) (.fork (.fork (leaf 0x1021842e851) (leaf 0x10e615266)) (leaf 0x19e31c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x7)) (.fork (leaf 0x1a224446889) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xf75e725a)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0xc05792f0)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x12964b276)) (leaf 0x1f23646a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x15224444809) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xe7dc838e)) (leaf 0x1ee2dc4b837))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1de3ac678cb)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1378be)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1422644a889) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x1035ff260)) (leaf 0x388350660c818a30842044))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xcf597242)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0x137e6827e)) (leaf 0x1f23a472869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 12 6 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 26 7 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(inc h 20 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(prev h 4 5 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 34 5 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(prev h 15 7 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 30 1 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(inc h 23 6 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 8 7 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(inc h 38 6 (by decide))⟩,(up h 116 [114, 124, 52] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1da3ac728ad)) (.fork (leaf 0xf21d432855) (leaf 0x142854))) (.fork (.fork (leaf 0xb212423809) (leaf 0x12581a)) (leaf 0x16e2d459833))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0xde19c27847)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x152874))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x1338b6)) (leaf 0x19e32c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x10ea1b)) (.fork (leaf 0x19e2bc4788b) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x12c8a8)) (leaf 0x10e1b9))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0xbc5712e0)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x125643484)) (leaf 0x1c23646b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1f23d4798e5)) (.fork (leaf 0x2022043c841) (leaf 0x1458da))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1288a0)) (leaf 0x1ee2e45b837))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1da3ac568ab)) (.fork (leaf 0x14227448821) (leaf 0x2bf))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x1368bc)) (leaf 0x3a43686b0d41a630849052)))) (.fork (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x13a2340e80d)) (.fork (leaf 0x16e27c4b817) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x1005f93f0)) (leaf 0x1a631c61883))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xcb58f240)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0x134e6227c)) (leaf 0x3d0760e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(pinD h 19 1 (by decide))⟩,(bitC h 27 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(prev h 3 4 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(prev h 33 4 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(pinD h 29 1 (by decide))⟩,(low h 105 [106, 107, 109, 97, 73, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(prev h 22 7 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 7 6 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(inc h 37 7 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x2023c4748b1)) (.fork (leaf 0x1ee1dc33837) (leaf 0x145683504))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xdfdb836e)) (leaf 0x1722d452895))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x17a2b44e88d)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x185703604))) (.fork (.fork (leaf 0xe619431843) (leaf 0x110e1a432)) (leaf 0x1c2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x2102202402803004)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xfb5ef25c)) (leaf 0x1fa2f45689d))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xc3d802fe)) (leaf 0x1d62ec5588b)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x12d653278)) (leaf 0x1fe37c6b8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1f23dc798b7)) (.fork (leaf 0x19623445883) (leaf 0x15069928c))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x12a824)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xb355f2bc)) (leaf 0x15e2a4538a3)) (.fork (.fork (leaf 0xde1a433827) (leaf 0x11de34270)) (leaf 0x1ee3646b8c7)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x15a29416825)) (.fork (leaf 0x17627c4e89b) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x105e04406)) (leaf 0x1181c7))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0xd2d9e33a)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0x1021c434851) (leaf 0x13a66d4d8)) (leaf 0x1da3ac5586b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 13 5 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 27 5 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(inc h 21 4 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(prev h 5 5 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 35 6 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(prev h 0 7 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(inc h 31 3 (by decide))⟩,(up h 107 [108, 99, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 24 4 (by decide))⟩,(bitC h 34 1 5 (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 9 7 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 56 [52, 64, 40] (by decide)),(prev h 39 4 (by decide))⟩,(up h 117 [118, 85, 53] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1d632c5586b)) (.fork (leaf 0x1e61dc39833) (leaf 0x13be704de))) (.fork (.fork (leaf 0xce12423843) (leaf 0xd5da4246)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x7e0ec1782b)) (.fork (leaf 0x17627c4d81b) (leaf 0x150870))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x108e0a264)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1161f7)) (.fork (leaf 0x15a2744688b) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xee5d53a8)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0xb6565234)) (leaf 0x10d1a7)) (.fork (.fork (leaf 0xde19c23827) (leaf 0x1398c2)) (leaf 0x1ae34c63857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1f63cc698b3)) (.fork (leaf 0x1021e434839) (leaf 0x1448d8))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xe25bd24e)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ea3545a895)) (.fork (leaf 0x14227c4e891) (leaf 0x1578fe))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x11361f26a)) (leaf 0x1e234467851)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x11620c05803)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xfcdf23e2)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0xc6d8623e)) (leaf 0x1da2c45688d)) (.fork (.fork (leaf 0x1da1b43284d) (leaf 0x130e5a27a)) (leaf 0x2023846c8d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 10 6 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 25 3 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(bitC h 58 1 4 (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(prev h 17 6 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(inc h 1 6 (by decide))⟩,(bitC h 18 1 0 (by decide))⟩,⟨⟨(up h 51 [55, 35, 19] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 107 [105, 99, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 14 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 28 3 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 21 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 6 4 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩,⟨⟨(up h 54 [50, 38, 118] (by decide)),(inc h 36 6 (by decide))⟩,(up h 112 [108, 104, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1e23bc678af)) (.fork (leaf 0xf21dc33857) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xd214424809) (leaf 0xdc5b1360)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1b23542c855)) (.fork (leaf 0x14227c4b88f) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x10de14266)) (leaf 0x1de33c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x5)) (.fork (leaf 0x14224446889) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x12d82a)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0xbf57723a)) (leaf 0x1d62b4558a3)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x128649276)) (leaf 0x1f23646a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x18628c41803) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xc214426811) (leaf 0xe75c738c)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1ea3946a8c5)) (leaf 0x1ca2a4528a3)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x118e2a26c)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x13e25c0f817)) (.fork (leaf 0x1722644b889) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x102dfe260)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x1021041e839) (leaf 0xce595242)) (leaf 0x17e2bc5382f)) (.fork (.fork (leaf 0x1de1bc3382f) (leaf 0x13766727e)) (leaf 0x1e23a472869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 12 5 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 26 6 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 20 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(inc h 4 3 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 34 3 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(prev h 15 6 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 29 7 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 23 5 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 28, 64] (by decide)),(inc h 8 5 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨⟨(up h 55 [51, 23, 119] (by decide)),(inc h 38 5 (by decide))⟩,(up h 116 [114, 120, 52] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1e23b4758ad)) (.fork (leaf 0xfa1d439855) (leaf 0x13f677282))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xd95ab248)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0xda19426845)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x10ae0e41a)) (leaf 0x1de344678c7)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x15e27c4788b) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xf25dd256)) (leaf 0x1f22e45a839))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xba56d236)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x124e42274)) (leaf 0x1b235c6a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1021fc3783f) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xe45c1380)) (leaf 0x1ee2e45b897))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1422744c821) (leaf 0x2bb))) (.fork (.fork (leaf 0xea1a432825) (leaf 0x115623444)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1646c1580))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xffdf825e)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xca58d240)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x13466127c)) (leaf 0x1ca31452865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 11 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(prev h 25 7 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 18 7 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 2 7 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 33 3 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 14 7 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(prev h 28 7 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 51 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 22 6 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(inc h 7 4 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 37 6 (by decide))⟩,(up h 114 [98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x2023c4768b1)) (.fork (leaf 0xee19c2b837) (leaf 0x144e82502))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xdf5b736c)) (leaf 0x1722d459895))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x2023f44087d)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xd619431843) (leaf 0x110619430)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x72064)) (.fork (leaf 0x1a625c49883) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x12e8ac)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xc357f23c)) (leaf 0x1d62bc5582b)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x12c651278)) (leaf 0x1c237c6b8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1ea3545a875)) (.fork (leaf 0x13623445883) (leaf 0x14f69752c))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xeadce252)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xb255d2b8)) (leaf 0x16a2b452825)) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x138840)) (leaf 0x1ee37c6c8d7)))) (.fork (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x14227c1081f)) (.fork (leaf 0x13e2744d893) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x105603262)) (leaf 0x1131c7))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0xd1d9c336)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0x1021c437851) (leaf 0x139e6c280)) (leaf 0x1da3ac658ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 13 4 (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 27 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 5 4 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 35 4 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 16 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(prev h 0 5 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 24 3 (by decide))⟩,(bitC h 34 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(prev h 9 5 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 56 [55, 64, 40] (by decide)),(inc h 39 3 (by decide))⟩,(up h 117 [118, 101, 85] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13de74282))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x124898)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1722dc1c837)) (.fork (leaf 0x17a2844e895) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x109e0c416)) (leaf 0x1d633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x2023e4748d9)) (.fork (leaf 0x19e2444788b) (leaf 0x1488e0))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xf05d9256)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xb8569236)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x122e3e272)) (leaf 0x3d86f0d81ae34863096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1021f43a83d) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xe35bf37c)) (leaf 0x17e2e45b837))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1822844f899) (leaf 0x2b3))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x114621440)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x12222408809)) (.fork (leaf 0x16e27c4c897) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xfedf625e)) (leaf 0x17e2bc4f83f))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xc8589310)) (leaf 0x15a2944682d)) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x13365f27c)) (leaf 0x1ea3b472865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 25 5 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 18 3 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 2 3 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 32 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(prev h 14 5 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(prev h 28 5 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 22 4 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(prev h 6 7 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 37 4 (by decide))⟩,(up h 114 [118, 122, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1fe3bc678af)) (.fork (leaf 0xee1cc2b837) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xdd5b3364)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xea1cc32863)) (.fork (leaf 0x1be2fc5089f) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x134838)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x5602c)) (.fork (leaf 0x1a228448889) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xf85e925a)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0xc157b2f4)) (leaf 0x1d62bc558a3)) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0x12a64d276)) (leaf 0x1b23544c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x15226444809) (leaf 0x14685c))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x1298a2)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ee3cc6b8d3)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0xde1a433863) (leaf 0x11ae2e26e)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1722844c889) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x103e00260)) (leaf 0x19e324638c3))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x122894)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0x108a0f) (leaf 0x13866927e)) (leaf 0x1d239454869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(prev h 12 7 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 27 0 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(inc h 20 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(prev h 4 7 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(inc h 34 7 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 30 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 23 7 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(inc h 38 7 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1ea1d432855) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xa212422809) (leaf 0xdb5af24a)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1a233c2884f)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x10ce12266)) (leaf 0x1be33c6584f)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x19e27c4780f) (leaf 0x159eac292))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xf45e1258)) (leaf 0x17a2ec5583b))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xbd5732e4)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x126645274)) (leaf 0x1f23646b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1f23d4798b5)) (.fork (leaf 0x14622c41803) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xe65c5250)) (leaf 0x16e2cc4b837))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1f63ac5d8ab)) (leaf 0x16629c51883)) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x11762726c)) (leaf 0x1b235469855)))) (.fork (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x114197) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x1308b0)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x121812)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x13f84e)) (leaf 0x3b0740e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 12 3 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 26 4 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 19 4 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(prev h 3 6 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 33 6 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 15 4 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 81 [83, 89, 65] (by decide))⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(inc h 29 4 (by decide))⟩,(up h 106 [105, 108, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 38 0 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1021e43a869) (leaf 0x145e84506))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xe05b9370)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1be33c4f88f)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1568fc))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x11161b434)) (leaf 0x1a233c64851)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x2402803004003004)) (.fork (leaf 0x1aa2744a893) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xfbdf025c)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xc4d82302)) (leaf 0x1622b45288d)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x13d84a)) (leaf 0x1fe37c6b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x15623c45883) (leaf 0x14785e))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xecdd2254)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xb4561234)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0xde19c31847) (leaf 0x11ee36270)) (leaf 0x1b235c63857)))) (.fork (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xde19c17827)) (.fork (leaf 0x1762744d893) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x106e06262)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0x123896)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x13ae6e4da)) (leaf 0x1de3ac6586b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 13 6 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 27 6 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(inc h 21 5 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(prev h 5 7 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 17 3 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(inc h 1 2 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(inc h 31 5 (by decide))⟩,(up h 107 [108, 99, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 24 6 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 39 5 (by decide))⟩,(up h 117 [119, 101, 53] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1e61d439833) (leaf 0x13be70280))) (.fork (.fork (leaf 0xae12423843) (leaf 0xd55a3246)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x7a0ec1682b)) (.fork (leaf 0x17627c4d88b) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x132834)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x10d1f7)) (.fork (leaf 0x13a2444688b) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xee5d5254)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0xb5d64234)) (leaf 0x34c3985b0a814e28843026)) (.fork (.fork (leaf 0xce18c23827) (leaf 0x139842)) (leaf 0x1ae34c63897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1021e434859) (leaf 0x144858))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x12781e)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ba3544e895)) (.fork (leaf 0x14227c4e899) (leaf 0x15787e))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x1358ba)) (leaf 0x1e234467891)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1aa2744c895) (leaf 0x160eba572))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xfcdf225c)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xc658523e)) (leaf 0x1da2f4588ad)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x13065927a)) (leaf 0x116a2b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(inc h 10 5 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(bitC h 58 1 0 (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 17 6 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(inc h 1 5 (by decide))⟩,(low h 83 [84, 81, 91, 67, 115, 19] (by decide))⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 50 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 21 7 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(inc h 6 3 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 36 5 (by decide))⟩,(conC h 10 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1e23bc758af)) (.fork (leaf 0xf21dc39837) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xb214424809) (leaf 0xdc5b124a)) (leaf 0x16a2cc51833))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xbe16c2b853)) (.fork (leaf 0x14227c4d897) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x10d613424)) (leaf 0x1be33c6384f)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1a224447889) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xf5de4258)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x11d88a)) (leaf 0x15e2b45582b)) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x13b8c6)) (leaf 0x1c23646a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x18624c41803) (leaf 0x14c691520))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xe75c7250)) (leaf 0x1ee2dc53897))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1ee3cc5b8b3)) (leaf 0x16a2a4528a3)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x11862926c)) (leaf 0x1ea3746a855)))) (.fork (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xbe15c0f817)) (.fork (leaf 0x1422644b889) (leaf 0x14d86a))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1025fd3f8)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x1021041f831) (leaf 0xcdd94242)) (leaf 0x17e2bc5582f)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x136e664ca)) (leaf 0x3d0760e81ca388620a4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 12 5 (by decide))⟩,(up h 89 [90, 81, 25] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(prev h 26 5 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 19 7 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 13] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 15 6 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 29 6 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 23 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 64] (by decide)),(inc h 8 4 (by decide))⟩,(up h 87 [85, 95, 23] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(prev h 38 4 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1e23b4758e5)) (.fork (leaf 0xfa1d439865) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xd8daa248)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0xba15426845)) (.fork (leaf 0x1ba2f45089d) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x10ae0e264)) (leaf 0x1a233c6588f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x19e2bc4888f) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xf1ddc256)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xb9d6c236)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x13a8c4)) (leaf 0x1f23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1021fc3785f) (leaf 0x14968b514))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xe45c124e)) (leaf 0x1722dc53837))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1c22844f891) (leaf 0x2b9))) (.fork (.fork (leaf 0xea1a432845) (leaf 0x11562326a)) (leaf 0x1e635469853)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x19222424809)) (.fork (leaf 0x16e27c4b893) (leaf 0x1646c1298))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xff5f73ec)) (leaf 0x2023045c8a1))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xc9d8c240)) (leaf 0x1da2b44682d)) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x133e604be)) (leaf 0x1da39452865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(inc h 11 5 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 25 7 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(inc h 18 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 2 6 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(inc h 14 7 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(inc h 28 7 (by decide))⟩,(up h 105 [106, 121, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 51 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 22 5 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 7 3 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(prev h 37 5 (by decide))⟩,(up h 114 [118, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x2023c4768d1)) (.fork (leaf 0xfe1dc2b837) (leaf 0x144e82286))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xdf5b724c)) (leaf 0x1722d4598a5))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x2023e440879)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x1558fa))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x110619268)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x6a054)) (.fork (leaf 0x16625c49883) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x12e82c)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xc2d7e23c)) (leaf 0x1d62bc5588b)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x12be50278)) (leaf 0x1ba3544e85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1ea3945a875)) (.fork (leaf 0x11e23445883) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xae15429813) (leaf 0xea5cd252)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xb1d5c2b6)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xd219c31827) (leaf 0x11c63126e)) (leaf 0x1b235c69857)))) (.fork (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1422741081d)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x1318b2)) (leaf 0x38c3986b0c818e30843046))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0xd1d9c244)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0x1021c437869) (leaf 0x1408d0)) (leaf 0x1f63b47586b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 13 4 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 27 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 5 3 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 35 3 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 16 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(prev h 0 4 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(inc h 30 7 (by decide))⟩,(up h 107 [108, 105, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(pinD h 24 1 (by decide))⟩,(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 9 5 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 117 [118, 125, 53] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1e61cc29833) (leaf 0x13d673282))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x124818)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x109e0c264)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x2023e47b8b9)) (.fork (leaf 0x15a2744680d) (leaf 0x148860))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x12b8a6)) (leaf 0x1822e45a839))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0xb7d68236)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x12263d272)) (leaf 0x1ae31c4b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1e634c59873)) (.fork (leaf 0x1021f43a86d) (leaf 0x148689510))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xe35bf24e)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x14227c4e89b)) (.fork (leaf 0x14227c4e821) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xea19431825) (leaf 0x11462126a)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x18620c21803)) (.fork (leaf 0x13e2644b893) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xfe5f525e)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xc7d8830e)) (leaf 0x1da2b45288d)) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x132e5e27c)) (leaf 0x1d2394628a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 25 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(inc h 2 2 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 32 5 (by decide))⟩,(up h 107 [99, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(inc h 14 5 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(inc h 28 5 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 22 3 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(prev h 6 6 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(inc h 37 3 (by decide))⟩,(up h 114 [116, 98, 82] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1de3ac678af)) (.fork (leaf 0xee1cc33837) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xba14426845) (leaf 0xdd5b324a)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xd219c32863)) (.fork (leaf 0x1be2844f88f) (leaf 0x1548f8))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x10e615428)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x87)) (.fork (leaf 0x16228448889) (leaf 0x15ceb2294))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xf7de825a)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0xc0d7a2f2)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x129e4c276)) (leaf 0x1f23646a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x19224444809) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x129822)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1ea3cc6a8d3)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x11a62d26e)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xba16c0e81b)) (.fork (leaf 0x1722644a889) (leaf 0x168eca592))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x1035ff3fc)) (leaf 0x1131c5))) (.fork (.fork (.fork (leaf 0xc611c21803) (leaf 0x122814)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0x10716f) (leaf 0x137e684ce)) (leaf 0x1d239464869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(inc h 12 7 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 26 7 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 49 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 20 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(prev h 4 6 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(inc h 34 6 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 30 3 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 23 6 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 49, 1] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(bitC h 54 0 3 (by decide)),(prev h 38 6 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1fa3b4758ad)) (.fork (leaf 0xfa1d432855) (leaf 0x1428d4))) (.fork (.fork (leaf 0xd212423809) (leaf 0x12589a)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0xee19c2b847)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1528f4))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x10c611266)) (leaf 0x19e32c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x2023f4768dd)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x1596ab292))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xf3de0258)) (leaf 0x17e2f45d83b))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0xbcd722e2)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x125e44274)) (leaf 0x1b235c64859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1f23d4798d5)) (.fork (leaf 0x12622c41803) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xe5dc4250)) (leaf 0x16e2cc53897))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1de3ac578ab)) (.fork (leaf 0x14e29451883) (leaf 0x63e))) (.fork (.fork (leaf 0xea19422825) (leaf 0x116e2626c)) (leaf 0x1141d3)))) (.fork (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xda1341680d)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x130830)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xcbd9031e)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x134e624c2)) (leaf 0x3d0740e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 26 3 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 19 3 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(prev h 3 5 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 33 5 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 15 3 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(finish h)⟩⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(inc h 29 3 (by decide))⟩,(bitC h 40 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(prev h 7 7 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(prev h 37 7 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1f63d4798d3)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x145e84286))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xe05b924c)) (leaf 0x1ea2e45a8a5))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x15687c))) (.fork (.fork (leaf 0xe619431823) (leaf 0x11161b268)) (leaf 0x1e2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x610a212422843084)) (.fork (leaf 0x16a2744a893) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0xfb5ef3dc)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xc4581300)) (leaf 0x15a2ac4682d)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x12de54278)) (leaf 0x1be35c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x13623c45883) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xb615429813) (leaf 0x12a8a4)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x11a804)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0xee1bc33863) (leaf 0x11e635270)) (leaf 0x1b235c63897)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x7e0dc17827)) (.fork (leaf 0x13e2744d81b) (leaf 0x14f86e))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x106605262)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0x123816)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0x1021c428831) (leaf 0x13ae6e280)) (leaf 0x1f63bc7586b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 13 6 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 27 6 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(prev h 21 4 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(prev h 5 6 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 35 7 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(inc h 31 4 (by decide))⟩,(up h 107 [108, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 24 5 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 56 [64, 40, 24] (by decide)),(inc h 39 5 (by decide))⟩,(up h 117 [119, 125, 53] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1e61cc31853) (leaf 0x141852))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xd5da4346)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1622b41882d)) (.fork (leaf 0x1422744d895) (leaf 0x1508f0))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x10960b264)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x2023e47b8e9)) (.fork (leaf 0x13a2344580d) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xeedd63aa)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0xb6d66234)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x12163b272)) (leaf 0x1ee35c63897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1f63cc69873)) (.fork (leaf 0x1021e42c839) (leaf 0x147e88288))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xe2dbe24e)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1822844f89d) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x113e2026a)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x12620c09803)) (.fork (leaf 0x1aa2d44e895) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x12f82e)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xc758723e)) (leaf 0x1622b44682d)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x13165b27a)) (leaf 0x3846f0dc1b034050060))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 10 6 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 25 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(prev h 17 7 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(inc h 1 7 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 32 3 (by decide))⟩,(up h 107 [99, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(inc h 14 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 28 4 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 6 5 (by decide))⟩,(up h 86 [88, 70, 22] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 36 7 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1fe3bc758cf)) (.fork (leaf 0xfe1dc39867) (leaf 0x14267d284))) (.fork (.fork (leaf 0xd216424809) (leaf 0xdcdb224a)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1b235c2c857)) (.fork (leaf 0x17e2844f897) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1021842e859) (leaf 0x10de14426)) (leaf 0x1de33c6384f)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x85)) (.fork (leaf 0x16224446889) (leaf 0x14a864))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x12d8aa)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0xbfd782ee)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x128e4a276)) (leaf 0x1b235464859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x13224444809) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xe7dc8250)) (leaf 0x1ee2dc53837))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1be35c678c7)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x13783e)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xee15c1b817)) (.fork (leaf 0x1b22644b889) (leaf 0x1686c9590))) (.fork (.fork (leaf 0xbe1742d81b) (leaf 0x102dfe3fa)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0x1021041e831) (leaf 0xced96242)) (leaf 0x1de2bc4782f)) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x1376674cc)) (leaf 0x1f23a4728c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 12 6 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(prev h 26 6 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(prev h 4 4 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 34 4 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 15 7 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 30 0 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 52 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 13] (by decide)),(prev h 23 5 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 24, 64] (by decide)),(inc h 8 6 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(prev h 38 5 (by decide))⟩,(up h 116 [114, 124, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1fa3b4758e5)) (.fork (leaf 0xea1cc32855) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xa212423809) (leaf 0xd9dac248)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0xea1942a845)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x133836)) (leaf 0x1a233c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1f63cc758bb)) (.fork (leaf 0x19e27c4788b) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x12c828)) (leaf 0x3703e0600b916c2a04c038))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xbbd702de)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x125643274)) (leaf 0x1b235c6a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x128820)) (leaf 0x1722dc4b837))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1622bc568ab)) (.fork (leaf 0x1c22844e891) (leaf 0x2bd))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x13683c)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0xba1340e80d)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xffdf83ee)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xcad8e240)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x1346614c0)) (leaf 0x3d0760e81ca31052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 11 7 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 92 [91, 96, 84, 76, 124, 28] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(prev h 3 3 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 33 4 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 22 6 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 7 5 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(prev h 37 6 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x2023c4748d1)) (.fork (leaf 0x1ee1dc33857) (leaf 0x145683286))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xdfdb824c)) (leaf 0x17a2e45a8a5))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x2023fc4087f)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xd619431823) (leaf 0x110e1a268)) (leaf 0x3b86f0d019e3286308e)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x73066)) (.fork (leaf 0x1a626c49883) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0xfadee25c)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xc357f2fc)) (leaf 0x1d62ec558a3)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x12ce52278)) (leaf 0x1c237c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1f23dc798d7)) (.fork (leaf 0x15623445883) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xb615429843) (leaf 0xeb5cf252)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xb2d5e2ba)) (leaf 0x1ca2d452825)) (.fork (.fork (leaf 0xde1a433847) (leaf 0x1388c0)) (leaf 0x1be3646b857)))) (.fork (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xda19416825)) (.fork (leaf 0x13e2744d88b) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x105e04262)) (leaf 0x1151c7))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0xd259d338)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0x1021c437831) (leaf 0x13a66d280)) (leaf 0x1da3ac6586b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 13 5 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 27 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(inc h 21 3 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(prev h 5 4 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 35 5 (by decide))⟩,(up h 111 [112, 103, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 16 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(prev h 0 6 (by decide))⟩,(up h 82 [90, 114, 18] (by decide))⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 107 [108, 111, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 24 4 (by decide))⟩,(bitC h 34 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 9 6 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 56 [55, 64, 24] (by decide)),(inc h 39 4 (by decide))⟩,(up h 117 [118, 101, 53] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0xf21d439865) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xd7da8248)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x17a2844e88d) (leaf 0x151872))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x10a60d264)) (leaf 0x1d633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x2023e4748b9)) (.fork (leaf 0x15e27c4888f) (leaf 0x155ea4290))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xf0dda256)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xb8d6a236)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x12363f272)) (leaf 0x1c23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1021f42e83d) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xe3dc024e)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1c22844f899) (leaf 0x2b5))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x114e2226a)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1322240c809)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14c868))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xfedf63ea)) (leaf 0x118a2f))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x120810)) (leaf 0x1da2b45282d)) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x13365f4bc)) (leaf 0x1da394628a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 11 3 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 25 6 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 18 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 2 4 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 32 7 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(inc h 14 6 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 28 6 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 22 4 (by decide))⟩,(conC h 11 (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(prev h 37 4 (by decide))⟩,(up h 114 [118, 98, 82] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1de33c5786f)) (.fork (leaf 0xfe1dc33857) (leaf 0x1438d6))) (.fork (.fork (leaf 0xda17426845) (leaf 0x12681c)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0xde1ac33863)) (.fork (leaf 0x13e26c4b88f) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xce19431843) (leaf 0x1348b8)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x5702e)) (.fork (leaf 0x1a22c448889) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xf8dea25a)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x11e80c)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x13c848)) (leaf 0x1c23746a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x19226444809) (leaf 0x1468dc))) (.fork (.fork (leaf 0xae15429843) (leaf 0xe95cb252)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xb0d5a2b2)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0xee1a433863) (leaf 0x11b62f26e)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1b22844c889) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x103e003fe)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x9a12422843) (leaf 0xd0d9a244)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0x10a16f) (leaf 0x1386694d0)) (leaf 0x1de3b47586b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 27 1 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 20 6 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 16 3 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(prev h 0 2 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(inc h 30 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 23 7 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 38] (by decide)),(inc h 9 3 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(bitC h 54 0 4 (by decide)),(prev h 38 7 (by decide))⟩,(up h 117 [118, 119, 53] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1da3945686d)) (.fork (leaf 0xf21dc39867) (leaf 0x14167b284))) (.fork (.fork (leaf 0xb212422809) (leaf 0xdbdb024a)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0xb215c2a853)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x10ce12422)) (leaf 0x1de33c6584f)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x12223c46889) (leaf 0x159eac556))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xf4de2258)) (leaf 0x1f62f45d83b))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0xbdd742e6)) (leaf 0x15e2b45588b)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x126e46274)) (leaf 0x1b235c4c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x18622c41803) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xe65c5388)) (leaf 0x1ee2fc5b8a7))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1722dc5a8b3)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x11762744c)) (leaf 0x1aa34c62855)))) (.fork (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xde13c1780f)) (.fork (leaf 0x117197) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x101dfc260)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x10813f) (leaf 0x121892)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x13666527e)) (leaf 0x3d0760e81ca38852064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 12 4 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(prev h 26 4 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 19 5 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(prev h 3 7 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 33 7 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 15 4 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 29 4 (by decide))⟩,(up h 106 [105, 98, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 23 3 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(bitC h 30 0 3 (by decide)),(pinD h 8 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(inc h 38 3 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1f63dc798d3)) (.fork (leaf 0x1021e43a859) (leaf 0x146685286))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xe0dba24c)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1de33c5788f)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x111e1c268)) (leaf 0x1c234467891)))) (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x640a813024043084)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1606b9296))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xfbdf03de)) (leaf 0x1822fc5789f))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x11f80e)) (leaf 0x1da2c4568a5)) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0x12f65727a)) (leaf 0x1fe37c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x19623c45883) (leaf 0x1478de))) (.fork (.fork (leaf 0xe615429843) (leaf 0xed5d3254)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xb4d62234)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0xde19c31827) (leaf 0x11f637270)) (leaf 0x1ee3646b857)))) (.fork (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0xee19c1b827)) (.fork (leaf 0x1762744d88b) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x107607262)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x18a15426845) (leaf 0xd45a1246)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0x1e61dc3a873) (leaf 0x13b66f280)) (leaf 0x1f63ac658ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 13 7 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 27 7 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 50 3 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 21 5 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 86 [88, 82, 118] (by decide))⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(inc h 36 3 (by decide))⟩,(up h 111 [103, 127, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 17 4 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(inc h 1 3 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(inc h 31 6 (by decide))⟩,(up h 107 [108, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 24 7 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 10 3 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(up h 57 [58, 59, 121] (by decide)),(inc h 39 6 (by decide))⟩,(up h 117 [125, 101, 85] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x111e0b481a70499111628c894b0a2d110e43b887b11851106596819b165d10be21788b2887f0e3448d838e83930724118443d8c42219c42742d385a60b3c121417182ae05c42f54439865a1032213c791084d10ce146828f045d10be0f2876b084f1e54126441b8e921d34118440b85160a2411744099162065c47f819283cb22cc3b381e50ed5101613d8277045d100612b825d04850ffe6a58d5a866b0cd45c743fb866a2e321fcc33517150fde19a8b8887eb0cd45c342b185622a8a1f9c2b115410fc61588a9e87db0ac454e43eb85622a6a15ec2bd15290f9615e8a9287bb0af454843db857a2a3a1e6c2bd15190b7616e8a76877f0b7453a43b585ba29ca1d5c2dd14e10e4e16e8a6e8707002c5334381864628521bdc32314250de61918a1086eb0c8c5074373826a27ca17ec2fd13c50dc617e89e0860f0c1c4ea4325860e274a15cc9c5064a0ae44db436f864a26ca1b3c8ab0de50d7e455858286ab22ac26d404991520122100c2010dce22d21a6c867098e19221a5c753062a0baa1a4c2fb05d90d1e142822e866f17cc2b685dc866b2e0c0008b84865329e42ba8a7a807b08d401e823c861f22b42ee89390bb50b964f584c913d901de03b88b085bb29ac13a8a6c857b2a2454580d59162035445b42b594f223e453d42b3954a2a9c07dc0fb115a168a158ca9704fe2a6209dca5914ae23cc517409d813a290a005c00b14a6290c153800b05ae0c8c529813b140a2854513800b064604d4529813b14aa28ec51e8a2f1446284c1948a02854f28644788a1a8277290c4fd88e513f9002e19a813b0646285c16b8a09061e27e417e89e905660ac415a82bd05ba0a9c0058d591aae25e2005c00b130d0a9e153899485bb0b744cf42bd857a26b215ac2b513790ac615889cc85670b944ed413b86460b5c09a82fd060e28ac5168a1b142a281450389fd13ea278c4ea833705720acc4da89b71362269409d89a2866f271429789c0866b0c8c16b8135147e29045178327144e2854503832993e627ac47089ec864f28bc50c88ed14350c9619289a104a2268a192c2b313490c8e505827d14190b5e09a830f13ed04d6191832505ae0ae415989c7139227044da89b71362269409a89a2864b0c1c4eb432385fa2792187c30f060e0b944ec430f85fa279a183c9cf0006274217ec9dd04e6277a172c2b105ae272a158c2b5056226ea15ac2bd056a26aa15ec2dd057a267216ec2dd05ca355c6aa897685cb002c4c242dd854e264a16bc2b1057226e2158c2b5056226a215ac2bd056a266a15ec2bd05ae35546a9897485af002c4c142bd854e264215cc2b10566269a158c2b50562266215ac2b50572354c6a889728573002c4c042b5854e263a159c2b1132e0acc15a8d4f1a9a25ba15ac00b12f90ace153898a85630ac41598d511a9e25c2159c00b12fd0ac64c682a791522622005c8a512f50026004893700150a86004893500150a7e004893300150a76004893100150a4e00489290015001e00489110015001600288d3000d09fe00288d1000d09f600288cf000d000e00288cd000d000600088cb000509d600088c9000509ce00088c70005094600088c50005093645588a7117d090e45488a5117908c645388ab117508be45288a9117108a6450800a844f227c00542259136002a111c88f00150886446800a843f222c005421d9112002a10dc8870015086641c800a842f20dc0054215906a002a103c833001507ee3e2800a83d71c2c00341e98e12001a0f3c707000d0796382800683c71c0c00341e18e02001a0efc6ff000d077637e800683b31bec00341c98db6000a0dec6d5000506c6369800a835f166400341ad8b2e001a0d5c595000d06a62c98006834f164400341a58b1e001a0d1c58d000d062e2c580068313162400341878b0e001a0c2c55d0005060e2ad8002830313c4003416d89de001a0b4c4ed000d0596275800682c713a4003416189ce001a0afc4e5000d0576271800682b7138400341518966000a0a6c4b10005052e2578006829312b400341478952001a0a2c4a7000d050e2528006827b128c003413b88ea000a09ac473000504ce0038471000904c6003846f000904be003846d00090486003846b0009045e0038469000904260038467000904060018465000103c600184630001039e001846100010396001845f0001038e001845d00010386001845b0001037e22a800881bb114c00440db889e002206cc44d0011035e223800881a7111400440c788820022062c43f0011030621e800881770fec00440af87f20022056c3f7001102ae1fa800881530fcc00440a787e20022052c3290011028e193800881430c94004409f8646002204dc2270009021e11280048107088400240818436001203fc219000901f610b800480f70854002407983ce0022038c1e50011019e0f1800880c30784004405f81c6001202ec0df0009016e057800080b302b400040578102001202ac07f0009014e03e800480a301ec002404f80c20002026c057000900f602a8004805f01440024027809a0012012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x12e613984b88c5f09cc27a84b88c5b09442a844db83e222cc10081f309b61da2031c27300e6018a0f6c00103e60cbc0f6445584ea03fc06680b08013002422a462b8f8211aa314c27308c10cde19b88ac8a3729642a58a5688a3146c4a185208777191c4a2864485430bfc15083bb08a113ce262827d0d221ea427946278d96002441687bf11450e1e1c388b68bbf177c456462380021b7230cc7db1169185e14f88908c2b0a84228461384fa13ca308c76d116518363b488b28bf700040f6435580ee0d522f8c76b11650a4e14987c686c30d8445a45e784ea02c2151c2a31165179613980628bbb0944014436986d222d21b2c36511690d8e1b188b48bb70e2445b4391872222da1c7c38f116d0e361c688b687fb0a741fe412b825622b2092c1251159049e09388ac825304a4456455f84ea157a0c8c1911161064e0c988b0831f063c4584195832a22c22ecc7dd1169175e3ef88b48b83177445644578bae22b21dac7e111690de6150889c860f1f5c45a42a78012115a042c3b5010a298452b854b14b102162e0837914860a9c1bc8a430b8202141838a35143a0dd42ac82e506e20c942d3836f135e23644d842a7945e28cc1538306810b28640428a1a893f310c24f8c448bab131c43385750c7d048e09188ac8ba722dc21a88b701a20b42045c08f011608ba2e8c6ab098e14722e7cadb0bf62b722e3c7a10f52230a2d3c5a713850de61bc8a4a88bb117468f45c388ba34722e0c37914990b9617289ee8ab315644ff41d7916201d40eb818c8b7f2fc412f8bf28b7709f426287ad09e516e66218797188916de304816f049a16be00282428b572da40e88b668b4b2cf45908b188a471e8c46143d987b222da283c433081913ae458843500da0632152c8b304da0bec152448190c22174461438b84da0bc21c1c82b09a2201a1bdc7930f1e230a1b9c43503190cce2d285a9046107460e888b0864f07040da417f82fe05f411742e385c61e5c45943238b6e16e411842dd916a0ccc1db836085af0e2c45b42d187c613aa166c25109010af62d985ad04610ad632389530c850ac643281358ad618fa04ec2d1059a2302005c2b50b560ac415e82fd150e0b741bd8373001604d416b832314ce295c5348a19064e027450d8a590a0e27b204ec9f3140e027450d8a590a4627f204eca151406284c5148a3b013a293a1b9c37314460e0c09d8a3686f70e0c09d837b147629440058a688b570acc55842b5958a2b0c2d58ab3056a2ad22d5c2fd15060f941f983bf85662aba17ec3bf0b560de452882fd06f628f22d5ca6506f2292c5218a6314b223d452b437985fa28e451b8327060f0ae450f42fd85720dcc51242b986f216ac2d782fd060e169c15c45af85ca27c22d5c5591401169e4df849d1381168e5ba800716ed166e5d780051761166663e87c118fd165e2cc8597116a33c440f8cf28b3322b467883c919e5165e67883c519e5117622e8d1b10e6346222ec45d1169165669d82a11a790e066a180091a890dee1b98a290702156416b8a0486e70dec2ca82e506e516562ac8a028b272e8c45b8213174106360c688b08b2321942c7c5730c7d15664fd807713f9155652b8a590ab21554126458d97d62ffc6008bf117e62f9448e8bdc8b17093413e82428b1312242ef457d800215f22c3c7350e5e0784248824c8b071ce42b045819126206c404457f90422054405457d83e607b22bdc80d12d220222b4c4c10c9115962b9864488ff0c0c17d847f0a39158639f824c8abb2064405455b86020bb22a9c8b503d6078c3ed455189ee121424044b98ea212f425c45278a4e14722a7c8b50dca1f840f081eb0e5915363e186f68a83035403b818c8a77139c299c4f509ee08c2265c4c304e61d4426584608a5f219c3204525999e0e8466841d983be0764286450f8bda06240a5824c8a1b22cc281896b0ed9141645a87dd12ca1f7a0b6c16102da14da281c765116506262f481890bd914061358263048513fe018826b046d13f65968695165d13c66218c4505aa1eac459435f8bd217b406a818906bd089635a8225088913be426896b10a50d1e1408346832f065c45844ed9012256c407407f857e01fc16244eb84220e1a274c5d9115906960c381a50bd5139e29c815d09cb151412644e381220c6417744e181220bba26dc8631169136618083030a3d135e0b9810b039a06ca269c0cf03191346386870f04610e661cc839b0485133643184b4896f22cc3b589650ed9057629c815d0a6912d63b388b28967105c199840c89631f6445a44af8f4e12b63d6824c89571e9c3d187ad049a180c46144a9916a0e6c05e8364894f0e4447e838a894b22c4064819d031d128e10482db0581128659681a1165d117668c8d1b08ba21a4459447b87aa11ea24fc79f0f36093223fc4c3116511f65708af688f7084412a44798ede22ca23bcd05053a341a23ac90b036911ce0e5844c85ab310c16a8c4488e30bbc49082ea88df3054615446d99160a4c64644699a4a11a2235c28305d5116e22d8d2e88d3116c69644678d861b3422688b088cb14ec49d853c88c71f0424d845288c313d425c445f999e0e74668445d9a32107468d445b9a520a7c69544598c6218bc11844498eae112222ac8951145114e29a894b0a6d113e49182ec889b05dc0d9444b8b422042224c7550461)) (q (ReplayFast.packedGroup 6 0x8ba3aec72f12ce1cc23adcadb0c022b7238fc3970e3d1d66596868f165d1c9e35086610d46319435383f90e4d1d5e3e0849b0e5d1d4e0b685f0835306a432245638462158c2af474d9876314209ec121021204f42874743972207fc5c9473b820a06ca39cc1cd08991cce05488c08e53115c0a285c08e4f1abc65187210e4b32d46638cda85c70b8c12147218d8a199c22d866b077e11a41f9471f872a230238dc0d5070d1c665858b208e2f124c41587308e2b124c415872e8e2715b431f4711800208c2385c4b103520ed2384c1b3120606e2383c545088d1c1626386b30a31075e458843501a2075a20ec875083a22ca381c63f02ca1912380c7450e82230a23fc3010a8611fa0ffc20103fe22ca2b0c5610d1e1a4c38045618d161a4c34a868f0ac2230a380c74304991bfe4108813101d1bf61de803304691aa60c888fb03251676354859d0d49086e10d88c2824b22b409288f702551bee1ec83d50e551bde085810d068d149e25e85270c511bd607a822e8ddb01dc03a85348dc31b8437686228de720942fc85ec8dd71cac39781dd0a1d1ba62d8882b100d1b9e11b891504751b7e03681908dbb130c2a1851c83cf175c0f384b08db722cc2628643030217c236cc865109d065e458819511ce065a36bc195031a014412146d580ee135416146d383e217ea368c20f0bf51b1e01686c68d9f07d42fd40cb8196179a366c345068608ba364c091062a0bda363c1fd078608d2253c4a7116d1076439841d11691a66431884e8ce30d0432e46638de2188a330cc5118a60b5461b865f9832308a32ec8b7086a033c1c3465b99a6156232cccad19810fde64e8c7307ed195e6248c5c8cab307c61c4653983e30ca328cbf71819193e5e68be08b472f345f3459b8b46166a326cb33168d192e1f58b1c8c8f2c1c58e463b960e2c8a1e6c3cd15ed09ae1358ad28b6f2ae456945ab84d62b322cccab91599165e2cb8cd50cc632fa2cbc5970cc6330a2cbc5990b2e198464f45998b3232ba2cbc59707ee197c63a45978b26197462f459387ea196c62543f587ea196461a43f587ea195c61043f587b6195460743db86e2194c5fc437186e216ac5f143718b260dc41ed83f51731164e2c98bce86e3165c1b8865116bd165e2ca864f169116562c5864d1669162e1f5864b163d0fae1f5864716110fae1e6863b15f10f3615983eb15c50ace13583cd159d09ae1c982b3157500a612880430051098e135873d0e8e098c2c544bb8c02059c2db44618eae12ec139862509aa118226fc6cf09bd11de41886f48643226434c404b8642012a15cc2b90ce10c9615c8a47064a165c52f439385720e4c2ca8a4888bb11dc22e46698cd21172336c4770cd91b16334866c8d83333467046bd9996338235dcccd19bd1abe6658cde8d5b329465d46a7994a32e2351cc6907f51a866208c568d3f30fc62b469d9882315234dcc3f18a91a4660a8c2c8d0b305c615468397da300a340cbef180519fe5f78c048cfb0fc45ec433596a60cd233dcb55066919e65958b408cef2bfc589467596022c52005c00b15dd19ce0058aec8ce3291c1c942b98ce20ae45104671943a28d21c0cd3307010fce698838087cb34cc69b43bf9a6234da042c08515ad0dbe0428ad4801702140058ad885fb0dbc55e40858ce20efc1f983e5010a0bf4542467186de2b02337c36f157d0e0669a838088b7349c22d445d9a2e1172336cd1508b9170e68985c28cd734442e1447799de11da334cced08ed169e67585a68ccf33a42d3455999ce1562332cce50ab1198e65585998cc2326a1fdcc7b07f50fe663c83f888db31dc2368599190911b62368c928cc3197c3308c710b323202330c46d191d197e62d865d988e196e6188659983a195e605865597ea194e5ef85ab8b262f2a1f8cb9f07e10fb65ce83ec87bb2e6c1ee459b972e0f6a2c9c3f50b56166c5ca85931749166e2cd8bb28b572ef45df433596ca0cd21d5cb6307550dd65b083748b472d741b843f58ca20fd42d18b5b0b562daa2d1c5a316f119465a2864f9662193658d864b960a191e57a863b95be0fae56583cd85662ada1c9ca5d06490ace2cb82b307d60f3453e8a5b07250ace1598aa88b2f29142caca1d14610b964d882e487ff26bc172438187fe0e042ca8d4087030e046a443ff87fe165c2ca8d3e8b2f0e046a3447788ee340c2cb8cf888ef11dc68645a78b4e34042cb8cf68b4f11dc68545598ab233fc2cb8cf48ab311dc68443fb87f6166464443fb88da325a1fcc3f90b32321a1fcc46d19290fde1fb859919050fde2368c9087e30fc41fb859317590fde2cd8bba87e32ef45e343ed87da0fc42c98baa87e3166c5dc43ed977a2f121eec3dd07da164c5d443ed8b362eda1eecbbd17850f6e1ed83dd0b262e9a1eec59b17690f6e5de8bc0866b0cd41ed85ab16e50f6e2d18b8087570fec1d585ab16e10eae2d18b7e86eb0fe41ba85ab16dd0dd62d18b7c86e30fdc1b885ab16d90dc62d18b7a86df0dbc1f8808515020f721b7c2b315590c9619283ed07b60eac53f432585662aaa172c3750ab20b941b8832506de169a31bc56b0c42157a2a8cc6f060631b2291c33309a208c424b855089571eac25544f19886311427885228c6b22cc26187a10ed518c6143831505d50e2e17d838a816309d419880b70161162645685f70b11) (q (ReplayFast.packedGroup 6 0xcbc140820f0af901f645b807d010e0e222dbc66f0b6d24a60e688b085e302441784927916a218c0f3492581562302490c33f068208ba48fc61f109d24762b3863e9237131c48cc6b30b21245e17680950ebd245663283f89227126c2f44103820601142ee49118d9a1eca1e0c8b507820e541b4490f90c62152486c095045d24162458234920322b424288988abf15ac2af448790ea121c11a4875892a21d2314c9010f8512f625e862892031bc43e7479f83a21c2219dc1770f3d0ce619c833b045d237e46f88b48bcb024c2f248fb846207440e681cb092a0af40c4853a8d471a8c35348f997922f4247ac65111e7099c13488c091e30acc1e6847d02b22b1a444cc4d08db2224630846c8fcb1f9466846a98d5222c23cec51d1272147a3b1c5f70f391d863b08763096123b60d6824c90db329c6588cc90d821b1422d87ef08d219ac412c8250ccd0de6436837884d32fc41348bf291d71b8c311426797e6099c5f848e997e224745f946578cae0fda472c49b0e5d238e07980f7045d238615e880691bf15cc40c84b091bb2c8459b4725910e1c9246cc8b510ca0ed2004c6cb001112ce2508441118102061c38081071d09c6138842d0965235e19f86d08b3f12642cf8485059923561d188c091a7167c31648d1916210d426948cf965a20fc59745758472244c11b40bf817e15d445648cd98a2336c6328cc707f2232e4438cb49193033c3b748c789860932462c8b707ae0e3a45fc3a5116d02e605b80b90c3122f60518003048522ee00182db048522e6433863e915f062c2f74577817202dc31f88651169049e45680bf024d03d606180f50bcd02fe05f8577116922ae5ee8bfd1792193a0bcc17911611e6e35f879a91532b6c56e816702de090a453c31d114b01d415f44e58a861392451c1fd076e08d2450c1f70479227e24d8538913b030c2f3489b84de083c369409b8136090a44cc8ad0ae6206422b459d8d861672448c4fb0a3909fe13f824c911f22cc4338200911b22cc23c860c8e430ffc66486c1104a1c823d0c3ff0aa232646008c1317f61e82393c3ff0aa23264393488b87fe1c82334c3ff0cd11a8e2a886a287ef32642a883f68cb70ffc32d466587fe1992236c55108d919be194866e8b371d0c2cd43dd8e860f721f6c74307d919f63a1867c86df0ca41b742fd86520bf2135c2e5065209aa042c32901090dc6194874305ca0dc2325c32905ca192a2c5c32905ca162a1fac2e50e860ca41fa43db85ca0ca43a183db181916ae17283290b55165617283290b2a2d1a1e6c32905ca0f32159c32905ca0aca1c9c32905ca0e4a09dc32905ca04ea1f5c32905ca0fac5914677801619da33ac00b0ce91b161ff86c488bb0ffc22e466d87fe19b22d3c3ff0b4d199e1ff86668d5b326435646a799321a9a1fcc55107f10fee2a88c6b07f5222664c8ca0910f3264651487f819e179a43ec22f068e21e610782be90771aac41d40ff81fe040c117487589ee16cc16648738216043411748698b6a0e0a430c61f1162072c0dd485f915a0f0c0918033006a111242ec5a516062c2a42dc813102e230a42cc121091e139a41bc8ad0b1212242fb8836907f1a4c347824c907b0c44175483b8d8616c43524213842622da41cc74f0ea208c241bc95109d120d65f8826317e51ba644b86e885570aac156818c8a9729642a58a569067286427d8a1a906322cc60d82d50571063e458843501a2063a3f1c2310dc61f8a416c7ed0461209e0e581ba904b337465e8cc4904722b424286b308ad208666780a319a1096e1728329056611f42e7425984b2096c460481f80660f0c096481b88b619ac23487ee90130e9c45b44ab843212aa3fec301089f113c17747ed916a218c339c6e30961002e19486730ffa2b1c3fa87ed00151ff61b7800a8feb0564559432994f21fd453c8a7b065202fc45647f5916a15dc53d43ff99fa20aa172c7f505ca122c1ff47f5915a0ffc01a82e48fdf34e41c047ed85fa02123f3c0f90fc30f541d947df8b9e2ad23eec8b704220f541c3403b807600ac2ee42d185a222da051c7ed0fd6093204fc0a3013e0b123edc21106220b223ecc8b50ae219040d78618828f15140a3851e8faf151c2a488c2840322cc10084c7096911e64a184788fa707a40f1860c8923093424884e68f9f20ac24d82bd0dd500e601580390bb91f1e1eb83b28f8b0c44415875683eb07d43d947c39056126c395457981ee22b22b1c231057a15e42b147b98d6e1acc0db80eb1159069e31f81a70c851c4e35987128f6708342fd430986121ecc4594517805a17720a4c149028e145a3d4c18b0bd5108621087a5881e10323a9c15b0ea51e866088727985230ec39343d987b21cba3cfc42b08191cee0e5873a8a6f057c0b4853682c722dc21a81628f3b17cc126479b8bea17b23b5c1e90ac1058e109876a82b7058c0ad8536864b331466b42b9984630dc626413b857204ec192479997a22f923cbc6b306991e0e401884e8eeb333c3f68cd082b32b6c0ac8adc8ee7310c1708c448ee310d410882bf124e0b2a3b7c8b705ae24641c7476d996233123b5c71f05ad1da64598165098a14ba3b3c3bf07e51d9656d860915b912be21b842910a1109606a82130849060662184af188905860b0815b0be105960c081650be1109645b8425072e0b5a3afc17302ea) (ReplayFast.packedGroup 6 0x1942348c9570d2111be4ab846e84d720cc135464b906626ec325458b906626ec2c543f592ae26ec419888707e90f6e419895713760f6a2d5c8330b55165641989bb0b290f3641989bb07990ace41982b2827720cc09d447d937611f21f5c9bb10660faa33bc9bb0ced002e4dd800b15fe2c5222dc9c308b511a64e1846893cb255c60849e393762bf24f0c9bb15f5277e4ab8c1293bb24ec460830b05e92766460893b061608d4016834705e926be4ec823c8c2308f418486fd135e08e2294c5290a5a1caa1ddc7bb092e1caa0f1c2b5077505260a48427049a078c3084037806e17724edc1a7085d1c5e0a4871691df0bb447782f493b30c244d7444783ca111a4ebc31901220baa4eac02d0051174626386ab09f2139429085d1136225961848234811f00b404780288777190c1dd841d12c9274e016804093a302fc31f49cf8f761f0a4e6c31508d51cce1b2873306c30d8406083648dfb0c0437e43719376255c41983710ca227141ed481b938619b440d40a392d209f405149cb817e18624e4c56b0451271e24d815d0dd50c6e24d882b0bd9065e06a85e882570c6c15340c3916203440cb405d80be017409540b3818602cc2f349c591d22f724e1c8b71a4210dc691467593762bf433a45a5964e16920d4c1af035118e60cf88b0888f18e42e885190286111a4e0c63f088e190a4dfc1830c7d26f605b80ca93772bc40bc8af290bb2c64592885c9373022418082ec933f22cc17a8303133d25866628c4d12c126de4658cc68deb26c411a42dd916a07f416e40fd81fa1bd24dac64f136719342cd49b1891600d445649af806a14624d6c1fd0479239e3298656858f0b1c47382c88dbf10b436f49ab965a067459748dd833e2c0c5978b0b11b926a60e680910e111d76268875c85230a4417549a79066290c2a582b2872720cc1c949a5961a2c8447649a389361eec39b49a1921a2fa24cfc4c70a052676117899b80e60afa30ec61b0c3a08c21c9c54b0725266613982308f3b23541888972898311644bd88b088ab1b3422a402f8d26130431e4027805e009c11c41238a3e14743ce80350d6e048a49dc2f9127509fe16d87a704fd229621a88a4914f084421a88a6932f2fc42808bf2932b2ffc2c68bf117e61d1c5e8873d119e264e1ba8b37169526465f888f58afa2fca3f7c95717fa30446118661186e24544658cc719b6199c22e845b0fde11a42e1866519ae3314658846d189a313c621865305be23d202cc059031925862368cb0909b2584426498f906211b24c6c24b0471262e2d1892c931322cc2638984930f033c0584375910e0dd22cdc8870b350eae44383aa8cf7221c33d4335910e0cd21b8c88706e10f6e44383da930b22cc43384b492c3258442a48d191a205cc4584983886a01b4161427f84fe090a1ecc3d507b1260641f81968407080c2fd481190560af4408497f812e0bb219cc4c7067125f613c82fb05d925ee0e581b28083023c02085dc92f3105430a48e1905623824bbc1e7035e0932029c2c900a60afa4bac3470da208ba4b9c2fb04da0bda4b8c1790c3e1cec458472590ce1d2c428468597a22fac2c6867f18261a14613869b18761a8c62886af122a1c94445494b8ace049a352c4f90d561a92073c10101ce126c4a5496f984630f435086a30d5e1b1422d87ef08d219ac3338cdb198e232c48a8c510cc216e46174969917e2024121460f95b6183c56e496789361b0c0c4474797e21d1c5f948ed96722c0c32348bd901222f2394c72911da17024b2c0bf06c112fe25f86250c7d258e24985f70bd9231e46388b28b3b187c2ce48bd917e22f24afc4d50a6925760e881ba918f231c21749598d6e18fa49fc8b30f2224fa083c10708e524e64338857079318843128230878b0f141e488b5103222b2498c93112721b72443cb590d6e2d5a042c887010a24245684085810a2ba2484cadb15ba2424563495798120a1c603492b90ca18fa102c2050bf5055e109820d0e55054e0ab815311812476009800f116e1b3421580cf05ad0b4645b82d107c6084449585da8673219c3598621123905fe0bf83390bcd18ce59d8b2f0c662bcc57d885c92ab09b4188893692a32ad42db88ad15ca2b9c0ac8ac70b31070604481c108e9253e0e8849b0bd911d623a81b6929b0c0c2f8494b857a17a24a3cc4d189e16e46178652928b20ac2254943915a17cc2b785c0928300d4166493f8dca2232316c0e50c59167e268859e92770bfc460493785f60bd249ac83911d524ce04487fc9263130c2a1851e925f0cfc1a088d48c5b0ccc316492d97f616fc45546798cf22c9458c4229916a2194258421b8452086a356ca43106604ea353c28110790fee1fd86ac87bb0fec353437586ea0f721b7c36f15d1221e0428aea8d5b221c35643f1910e32da1f6c3ed0e860fc45ed491187da2f5a486c3ed17a90fe663383f891ab024c48648d385aa22cc0c086070c0613c244dc1bd0cc51f8e43187e2907700544884623820213440ff8622895706b4255482989f220ea0fac27703e90026414800881eb02cc07a4859822e21623dcc6ab0f7115e635586b70d6615e40db475786221d5a3aac7550cc51b3e197820f0d9d1f4e19f889a892b1254469457d8e7a14043a3827e88f3333c668852511a9018e0ba8093050a018a1c4c1e3116607a423c87d2810f)))) (q (q (ReplayFast.packedGroup 6 0xdc45a81510c0222dc1ea849b0eaa13ec04a80930122022443883af075201fc372885503ce154c30c87f710bd01fe26384e513de1adc35581bb03a2139c29f87c10f7601dc21a897500fe033c059887f017e14bc0af824d0322000c3d0489b900a1fe41da81eb10bf07843984855875e0ec405f87a990fe26ea3d0c63904851d5643884c70ae2069c29786b70d5625743d44601875e0ea41d887c7116d161662182db188914a623e87df0651121e090849086d7310c6228773117606020a8c151116d0b1635b81ba82a300dc45a886302f213ec1d783a9076220bc1ea83d707960f4c30f80890122024c04a849b058a0f541eb861f0122126c0448037116a218c0bc84fb075e0ea41d8882f0e9622c40a881d103761adc26386210c4a27bc4dd84d10a5221fc377889b017e139415e8584858b25d413a84c70c4a1344458893d086a033c43f80bf0c021b7439984e513de1adc0dd81d109ce14fc03b84870f8206441438839058a21d406b836a890f024427d849b076205e41d484c7011213944f786b70376074427387b70d621ad431280bf09a222d4431875505d20a0c243882d07921fcc40986e310aa086c4e5475589ca27bc35b81bb03a2139c29f87c100ee0bd40c882c501ae24ea399c0bf116a218c372855313961bd60f087348dbb045c099818903a206ec4c086b70c7918063fc87ed057917ae30086090499161631e81ab835622ba0a8c151030a039a29ac6e30ea910ee21d842b10a9123e2728859091e10964a4853e82a31eec24d853502a2106626889ec86d724ec37a4361965a2cda096c4d1111502de26886ea814320044274037816e1e841d880370d6e11d44584037806e02dc14382ed05fe1bf4175830b01ba0c243a78751098e219c0508179075e0ea41d8882f0c7e111405f85cd10be06fc39982b109a214cc3ab86dd0af902f60ec872a806f02dc3d083b1006e1adc23a88b0806f22dc1e983cb017a219c0508179006e131c05b87a1075e0ea41d8863f017e04b40e181bf06d613d427b884f1002109411882b106c224ec3f7823c86d71e8441783b1016e219c0508179006e02f41d483af098e04b40df81c30c7e02fc45b83d30dfa18444f785450a8627042be886d06c20e5c34c87d506d6200420c873503be2232212c4c7075e0ea4212412d88ea22c205ec3af07520ec43f088b6814327ac3d080b7076206d40e1870900c2037c0e88037014213d427b8585105e1e8405b870903a20ec40da86b710ce131c4b889eb0936069405084f50c42134427b88390792018406f83af07520d7c39a812d017a04644a04585876206d435b8867098e18fc05f83af075217ac143883905da0ac42c245eb817e131c43383af075220bc3c185eb109e200424d85e903061094118474386121d0a2c2c2f90e651096096835f837a0c9c4c28309089d0c9e1368348834b06943d4863c825b1f0c47587c106ca0d8417780a91275028605b83b10f4206d435b8867098e109431f80bf034e0ea41d781e313d6070c384806101be0c9c01b882f025a18444f785470a8a150c4e0857d06be0a1c3a880a105da0d241b0830903b20ac44ec435f876206d443381c30e12018406f81d1105e1e0c428821f0bd6126c2f4818311620d7c2c283210d2e06843f749d989a21cd22f5c3af07520ec43e388b6884b27ac3d080b7076206d426388670d6e1c240e88327075220bc31089710c4a134424d8425017e02f408c863d12ca1ea42728611046a0c2417d826313ed10963d080b7076206d431289eb0c4213444b884c70d6e1c240e88327075227bc2a18425050e1d3c4fa82ea884b0ea43d080b707620c9c0da86b7098e27bc2a1812d0e1207444f589710c4a188426888b110ce070c03080df075e20bc45b898713b20d844fc849b098e1b8447584e5084a15c44f885ea93f31f3c1e487c104a227ca4fbc1d90e691ea60d587a893eb1f043e749f3868e0baa4f8c1ab0c7927be22889b112c927b624d87bb02ba18a24b2c9650a3927ae1d883af07521f8445b483d850e20f24f4c6b1118502de05b88b713ce05cc45849e7812a024c1d78974938707940b2824c8afb069c3088263003e15f205bc09501260ebc45b8975075e0ec405b887f116126ee04a8093075e25d24b7c93b05be17c24abc2fb03c925061318238806f00dc45b42a188461e9201bc2a102ee22c2015c02b006d0a861e983cb0f420ebc1d483b10542250438481b500c20a0c050841f0f49250604a8093075e0ec44ba80b710fe22c249ec1bf038a06ea094c0bf02511cd6398893d0e69071e0df81c70375249639e824c814324ec460823d01420bda150c1c30541092601685dd049208e2478c2d51831222e24c89408543104c15048878cd611a2419c1bf0375207e0558832891708d411c80a5124904b626380ad015608f430883090d6e207c094812d09161c12436c0ab0fdd20ce49d88c101420bd23f7c93b11820284177440f881e104c46044478dfa146422389b105f608d23d0c61f112e20a23a1c31509c11a164e187ee8b27255c4e1868487ef270c4b74329937620cc47842e592ae20cc4dd888707ee1d0c17283290b263172393c9c310d91c864e187208b2f255c4e187a084b726ec419825a8ab3270c39345519386222a1ffc957137620cc44383ff065232642a8874305ca165c2ac465192ae) (q (ReplayFast.packedGroup 6 0x245465383f71196333c66887750e4e0e9c3f7c36b11110b0603582e105811f3604a824885170a2c4cd47bf881620ec11747a997f627923a1c59908f91cd64e983468b972f745e48c2f0c9a166c45589e51846198461b89151196331c66d866708ba116c3b384690b86199466b8cc5196211b462685cb09e9164e5f4867f08de2f246178bd10b262f946218c450b2e1eb45f8868397d219fc2378bc9185e2f442c98be50ee623d42cb4551985e20d41b58bff0d36277c3518c270d5e30ec2a8466b88fa2c3232dc93b0479192e3e887cd096918e636189128c2311f432345fb988631143b9827e8be70c5404882ea8bdb19942efc5c308d117464da86508b972ad44568c43188a1dcc2c287ad115213e4326859b0b8b193c2dec9910ca1167e5e98be484ff1eb413f459d84da0bd22c7c197032102b65fd89e51845019e06f80ad00ce24ea2becadb15ba22a413e85ea8aa323342a84531996230dc44444ad9632269423e84c70eb61d9425b81e5095914b65a5837481370b24029809a8a5700c412e823889f328bc521854b0c95082e10585fa847b08f446d823a8147333c0518cd089eb309461b894711e23132094c6430c821adc094441990de21ac46143eb8832126c3dd895e8753193c3284365860208d21afc867123d0c6e1778471129906f6438858e81332cb431c8b2e80c306cc03081b4806f00dc45688b707ae16841ea88670d66131c19c81bd09f620bc27a84f70a66126c268883901320ebc222832706be079439a87c30a62143c18d81650b7a18f2138c179125206ca0f0c6b30e261b6c1264099875202620dec037115a1acc45b83d707d62d0c1d481bd07aa0ce40f08309120a168444c815d06ca24cc22884e5047a1cf465e8bf30a5206043a18a43145e30bc2a588b508be32a441c85cf158e2f744338b0318b22f2455988b104e205e40bb8173014226ec3e2866287d7225c2ce427185fa02144f18b0f15a22b944f08b0b0b4a0fac2c58b3916a20eac4868be917fe277c5a5837517a22f945fd89e5185230ec62889151196331c66d86750cf219ec33e86830d221a6c35186af11622c642ca859b0c9e19446128c37189a11b46588cc519ae169c22e845b0ece11a433585c31a1e196c13886591832239a274c70d07910ebe3c189230cc50b9617283f5185e16e432b41bd806e22b43598867098e06f431f8037115a16841d483af0a5613a43f983a9105e112c04c85cb0a3113a64568867098e1c4c0a184e8875f00dc4568339107214ac24a41bd806e22b419c81e11072219c2d083af07520ec42be87f3037a1f1c45b41bd806e22b419c86250a5a078441c83c909a2131c2d083a9105e112c04c851909f224143e182fb037a26222bec8ad02860cdc274452d87620ebc1d487e1116d14ae43384c7006e22b419c85a107521fdc0a18337013213a428c8485107114a6244854508a113e628c89ef0b8a14b429585ec89d3131c04c89310e0a09344ab890481331ff418080990469111e45685a11032250a1b2c46109361eec11884d10de21bea148c36906ca10744e841e3812227320f0c0e10b3d077634588c282bb22b42f9856d0bbd050e45685f7091213a201ac035091502f6563852880ff050c28e403780fe00dc45a83b11162057423a86b703ba206c05e81e10e9e14ca0f0c0bd02ba01fc1d888b108ea131c35b8037116a077440d84f50a6613dc268835f126906c63318471131102f61d483af02ba01fc1d888b108ea131c35b81dd03c600dc45a892b1036070441789ef052206c4143875110721e0c17682eb09a2125c17d87c1017a1c1a0d8c03700fe22c40ae81dd076211d426386b7116a24ac1d483af03c607044f78291036205a40df81c310c620bc2a487070dca22dc1e583d30936078441787f7014218ac2a741e18c2215f43f783d90e620a7c3df81e110b62362148c3af07520ec43f088b683bb01fc2638037116a188431281dd0a6613dc3a784d106be24d20eec15d00fe05e438481d1076222c423a89710c4a188426386b7038200dc45a8863075220bc4f785430a8a07741d483b1075e1f8445b41dd89a2126c0d2824d0dca226c37587c108e20bac331828703c9057627c81dd112e00dc45a886300fe20bc30f8699050e1d443a7834b107a0bac19187c102ba0ebc1d483b10f8e22da0aec9670d86126c0ae84e70f9e1fdc2a741dd89f20a0c30f87a9006e22d4431807f075e0ea44178783098e1aac158892b03c6069c223883d052220e43e084970e561cbc37e81dd0ba1111e35584c7006e22d443183a9088d21563e181dd09cd1ea6141882f006e22d43fb880510c601fc1d783a907621ea417587c109f2273442a87c7116d21564b384670936153c273481b898e0ac23d4c07f06220baa39cc4c7026b21c409a444d8e72113423a81d10d6e18ac24d81a709cd1e0e18482ec8a5316ac294449989320b32331c30905dd0866371866282a3169c40d407f80fe054401b88b510c60a1c04a885f05061a643c180a110a2225c44987f3116e279c00b82190ebe22c210cc8b1105e0ec445a83d509361d54263809109f60ebc3d4887f10aa1adc35887330a0a06ec27281d1129e14e410c88ae8f530ebc1d8892b017e1ea2457c7b70435217e1d783a907621f1c45b46018d6e15da03fc8b7012a01fc45888d70ebd01fe458882f0762) (ReplayFast.packedGroup 6 0x202a01ac283116222dc01a833b02ee22b403383d111fa0f8407581cb038e11cc0dd886f0386030c27580b310fe031c08c811b12762304132823280cf22b4458817713520a0c01a88b70852219c2638067197a30bc417849b0152084c1c283770412333c0628ac7156a0bf4042867513c62c0c587867916860cd445689a90d5a25444f08b0b0b4a2d3c1d583ed179224345ee8be90cfe31642a58a4319c60224049886f145e154446c80b310fe18ec4c38995194e277c34880d7130e22d443f80bf016609d424d84c70e1e1c3426883c9097e12f426587550a5e1ad435880770322067c1218003049a154c37289270e5a02e440987f10f6e086c42b40d78e6615f42c58b3916960dd45e88b190b2a166c327851913ca30a461d86a10cc21a8c48a86af1196331c66d866708ba116c3b384690b86199466b8cc5196211b427a865106fe0d7a062c70905d607443e084530f861cb4387870d12fa0ebc1e4838902c2143c2da85ad0a661132054c8ad116e22c401a81770852219c26389a909360a0c19d80a9105e22b445b8429050622c40bb80350676219c2638067163226a462c8bdd17921ab44a889e1197a2d0c5818ce3011213ec049886f0aa2236413a80cf016621fc4c3891d134a24f405f88b5194e2d2c1ba8bd117ca031424d84c7105e1c3c38684d1052e0f2425c84cb097e1d5403b82bf031a1f040e885390922144c0f240c58e6603141738757047a14044c180570dbd031655a82fd010a19d44f18b0f0cf20cd4356895113c22c2c2d28b4f07560fb45e4890d17ba2fa433f8b21132a277c3488ac70b32126c61782bf0592026c03b8295000630644678c270bce30ec4f286a10cc21a8c48a88cb198e1b042e587751042139429f80d70b7502a638482eb03a2037c0e287c108a601dc1618295018a0bb417f893b129a21b405380a905b60b8411c82d700620df2132c26104ca090a1bfc75910690df6064824281af07444c0406785060cec0bb842904220f3c1ef83110fb6014c14580c50da2102c49e8601127602cc200823c806b22c40bb88ad116e0d141a188d50e1226a43568ab5027e16640e280df03a20cb445a8871194e0db4667837f06fa2d0c4a889e114860a0c65e8429098e18045ee82eb08c601dc161819101ae316455a82fd010a19d44f18b03161e19e419a8b0b0b4a2d3c1d583ed179224345f4867f16322c844ca89df0d22152c263813f01be21c41418c2f115a338c2ad897d05da0ebc5178c1905fe24ec4a68067095a309c14e80a70f461eac56d8b4b187600d42ca83750d421ad4358859b17a21a8c461864f17ca1abc44a86848b97154432385ca8e231ab44a889e116162c8455a82fd010a19d44f18b0f0cf20cd42d28b4f07560fb45e4890d0cfe338c2ad85510ab1180646a83cf06221f6c3ce83af12de0bda1b1c40f06c5001623e800511ba22a22f3cbfb125a20d42cd875b11d114c622e866508b6170c1f28469070114ae0bb84730396226c0dd86010bcd0a5e14a829708221054164823d01bb037440f436386c622d21b4cc2f06d620d46288bfb122a27944658c230a621c821b1c36911ee0d8a1edc08d13a90d7e5e4854b07b503a607489bc85d3225c1af42c791d2166a13fc71111a9093e188824f049626344aa852b047a26c40168303129a111435b82e905d60b1c27d82e104fd0ba6142828105d21d7c353c8e3036919365968561165d165e5968b2f0b2706743d0427f84fe13622aac8b116862f2455a82fd010a19d44f18b0f0cf20cd433e8b19145e0e4c4a889e116162c8442e8b4f0756243462c8867115a023c5ee8be90cfe15642a88315135202442f9817502e625cc0d8828111c61cd460c86e5158e164c2cc837511562d2a2a8ca2f156a22b4521854b0651023e4588b4317922ad417e80850cea278c5878679066a19f4517839312a2278442e8b4f0756243426388ad0b7e092c4aa8681047a0c0c0f28551135202442f9817502e61a9c471808f068d15464588bc9156a0bf404289e3161e2c64517839312a227845858b2110ba2d3c1d5890d115a290c2a5855506522d2c32383750aa22f445f5427f8a8a09fa2acc64711da15465e48b4b132a0dd44ef8bd10d221542205c0f301ee102c4714551985e31642ac89e50a32166c3268b2d165e1d640ce88350aa2165c60c8be512aa2f7215cc2b908d922ae58c8b3711da22ac467455596322ad44568b3711da1d642aa8328920b2cb459788cf033e06742d748f5965a2cbc0cf819d080123c61f88cc68e832fc43a08bf291d3184432648db97e22fcc3a389248817102c10548ab8eca11f228ccbc9131501fe03f851885830b041214035875e00d422246f593ca23a445542df9886311416cc2d905be230209fc13f158d07ae0f586f491b303dc07983470da2238a466cb4f075522ee4c388d491430c54048834705d5226e04a834710dd21e6667896919a10fbe07b80f310bd0fa6170827e815700cc1b2409d885208bc205887880972b944f04049999e149423c8377013a0c2c1644027905e0254124802d0bba08e401380490156012c1f783e890df1b4446a43f797922f445f2858d13be309c5f5867f0d22329c1fb859313ca333c668877517f60e9c41a486b81e6261a42fc347133920ee12b88a08e4f0dac32b43f7994e30bc61d86a10d4622d46118661186e))) (q (ReplayFast.packedGroup 6 0xa5e4ef8c26852b0dbc4f14085810a278a138cb51075509be57389e083c307940f04149829222ca017c7c90f9600bc45e426582f21302130c3c90ac5093e30f827084331d2410c424b8dbe22c2124c0e10c5908ce0e5894e81e303c4311421b82f22182012c0250f8211c20fac32f03e9077621f88b681eb0d0407a41c784de1b3a0d0c4f51061067e07b83da823304642cd419d8f620de20c9c8b1085a064a076c0ed13a5066e12f823c80a30634028819483232c644d241218242123a0b7c279069105ae3d788c282cf21c449f40dd847a037417a41618e1e1c3423083c9056213420a2c37b0f1905062678612827f135425e413989ca10942734129965a2cbc27e81dc823711f431d41199606165208ac279126d044e1e487248223232c6588cc7198a336c66b86670a61043e0bb89a881bf0c443b840d792a22782065cbfd13c902e62b88307035e1902003c007112e001c41785b1100e1c3c386861d105102ae14185f2814f1c7c1b1403d960619441b88bf117e61d1c39e88ce806b05d443e40278d7e171a003c8b7115a00d44588007116a021c1e1845f1952316455a82fd010a19d44f18b03161e19e45a18335179219f426388671a1e338c0138179121605d40b9875f11c62354055844f075e00b412485170af228bc17d81e504722f740a081a70db618fc1c98c19158e2c6412689510b322c943b289e10c6611f45a789a507562d2c4868375197a1a0a013c8b7115a00d44588007116a021c22f8ca9156a0bf404289e316062c3c5a18bc91a1e02e44d48bdd0d5a25444f08b0b0b4a2d3c1d5890d17d2009c07980f711aa0d1c58c8cbd0e21009e55a82fd010a19d44f18b03161e19e45a18335179219f445688b1116e00d44d486ad12a2278458585a5169e0eac4868007116a02e45ee8be90cfe117c6548d0f19c607042a8863b163232f42ac4007915a22dc458803d0786021c00384c702f2242c0b9875f11aa113c2bc80c50faa24aa003c00700660d92003c8b7115a22c401e8087014e22b445888b71352126c01e8087000e20bc01385b501e603dc47188d5068e09cc38482eb03a21f0423184c710ce113c1d782fb018a07943a986e306aa143c26e872d08ee0122013c8b1115a22dc4d4849b007a021c1e184c710ce20bc4c388d50e1211d40e880df0d6e0694013822f068e09cc17587c103a2126c2638867089e0ebc17d80c5088a07943a986e3049a0af40a2894e814f03ac45d897a8093084c1b3403d807a02243fe403d915a22dc01a88671162131c6718b031a1e329c08980a7007a05e4563813f07c203ac065403d97922d0c58c8a2f072625444f08179135215444d28b4b06ea2f442a58a43156a0bf4042867513c62c3c33c83350cfa21745a783ab121a001c5ee8be90cfe2c2c590899513be1a4462c8c2f105e00f4449889501ae2f745e48b43163228bc1c9895113c222b44d48551134a2d2c1ba8bd117ca2ad417e80850cea278c5878679066a19f442e8b4f075624345f4867f16162c844ca89df0d2210d4024810e807b2d0c58c88b1145e0e4c4a889e1115a22dc01a8ca7014e05e44d48551134a2d2c1ba86210c4a13446718b031a1e044c5e48ab505fa02144f18b0f10ba2d3c1d5890d000e2f7462c86750cf20cd433e882f101e238443483c50dc623ac0628213197a00f422783f70aaa226c60c8879016609b416989828197030c43081c712f61adc0e1889b019602fc08d81190c7a068424540a799c62c0c45b80351a1e22b44588113000e131c433882f10a21a641138893014e05d40b988d91136113c23a80c50d6e24ac3e58cd1197a1552053cab505fa021433a89e316062c3c33c8b43066a2f2433e8a2f072625444f0885d169e0eac4868bdd17d219fc58c8b0b164226544ef869118b2131c21a8867185e22b44d48a430aa2152c4d28b4b06ea2f445f2811117922d0c58c8a2f072625444f088ad135215444d28b4b06ea2f445f2854b14862ad417e80850cea278c5818b0f0cf20cd433e885d169e0eac4868be90cfe2c2c590899513be1a4462c84c7185e029c1e3804901ae2b1c09f88fd07c203ac06181c7037613ac35b82b50342067449d88c104ca08f2088c10f01ae2b1c09f83d111fa0f8407580c3038e04e438481bb09d604a427d86b7038606840ce848b118200c408889ae82270db46678cbd0aa9043e24d8c59185e2b6c56e875b11a605bc0b3869b106a1a8c5fd89e5185230ec1b48c1904da0bec169823d046a0bd44bf8263021e044c3e0872d0376084c0e886ed058504461308242809322b41e38c59086a30bc56d8add0eb6045408888d302d6059c0dd869b106a037c3518bfb13ca30a461d8369183209b40248cbd0aa9035e5e485950b36193c28c89e5185230ec35086610d4624544658721196211b427a865106e22fc45f98b2d165e1cf42b040c586060bec4c4408f84da019e17d82f2800f22b445884c710ce20bc125823d06060bec18089890dc6001c312862100ce0f141274007806a22b445b88b1049608f417d83031312001c1e1808701722634016875e800f329c2638867129a0c0417c82ff07be10d46878b0319c6214434c8227043a32f4440808f11060c844338cd10eea11e43e580070a5e1da40cd869681730c4410884350786021c1f789870f9a217a054c4e50a66147a033c2bd09a2) (q (ReplayFast.packedGroup 6 0xeaa0d7c8b50ae206bc346868710b6175a2ffc4e70aaf1afc36588c28757155c1d545fd95b62b74302860b118517ae4158912890f042408b848682ab07c41e6403f807e05540a744c3830618620a0c4c3028117661f382a6876b0ed44a985d88bc315cc2f045af935616bc46745e7876e1f8205ac0b51139172e20e84170aa5170e2908964854b07f415245bb876e00dc1d941418a861e540a0459b800e0e420c5c4c71121061e0c3818a89772b7456d8b2d165e026434984ba8317062c3224557938a1ea2281cbe50f52155c5f942e381320b8a0b6c8b707960e541c6415b82da056c281420b83e6082a21cc4290871165645b832b07620e322c5c07306e5127e48d874f0ea20f2431082510a450b8e46788b1000626ac12140d9893e000c171408f862a023a063c867098e190a038c071018e0364460456f877a1f822b1c8650aa5079e45a85731032079a246c1d103290b3624682cc8ab7007c41a455992f622c2289c72b0e6e0b3412f8512895b12b445a45578f520eac39e8bf08aab11b416a8c4c84331c3410c45278ea2149a012c49d004a1caa290c9b10a41147e45b82110cb90ca607787c6817b0e4c05e425b84b60ca44564437929a08d60ff823487a322cc084812f084e1d2c30641b58d6e1aac0da4295852a2b6c04282fd156a2acc4838adc825b22dc21b888081c3038409643cd868e0f420c8c3cd032102e605c88b4898b187c28f4375898a22d20aec15d115905fe0988374801f003c0bf455390a625b4427440b8d72102a1afc34306bd05f6007817c85c70b8c621453185f61b1a295c1771279007600e80190901007e011801f090113362d0855c80b707fc0f884cd1165016602d8058898315cc1e486b31255080e2b7830e817b02f426041ef83de080a28fc8971051054666b8d0f02a1143e22984cf0a1d0e3645b839111fe0e32171cc450ee60b8a28cc4e5049a133c29e4513936208da27ec105125e1f1a27ac8ad0d66226222ac32b08a913763af81b287771c3c1dd42598632096226ac8b50ae621940f342a38546132448c44c58ae621942eb420d876e26b20f4c20d03d9077e0ef81e90e59130656388ad1566173c3a144bf916e10ac464415d8d660572154c2a9188508160f782048323064429641118d5e044225ecc4f08d912e60f48730895b15cc11441a98e0606a4126449389f60baa248c3471149123e188821100a506461c9866f15a2012c0c8448b999e33443ba83a706d5120645488ad0b9d11f617d88a288ef23543af897a88d307343af870887df12041f74459877a1f9a22ac3b90fcd0df62d3832506fa336207ec0fd077a0eca1b9c8b101a20dca226c459109d10fe140820a884b11bc34d440b903a06721fcc4c50c910fde45b80d111890e8e08283b280f7020c03d43a1903212c2179c3a30742230203dc07b0bb5096604582f28333066412c4325916e32f422f832487df185c46143ed8fca333a1f2c8b1085603440c64111985e0684330846d07f204421f0cb3704e10f46368822e824f0e4c09343cf97fe0b4a1dfc1c30c29049e2db804a824b0494093895887031adc263863e86ff1bc44e740dd880a03721b3c4270c0e0dea170c2e10701052e38a849302950d8e3b9865686c305ec4c340c5806e03120e0c0f903810b6e4888be88297052c2f742c585b60fca14dc1270c7d0a3646a862a851710b41454005800a0d820d8c5fd0bfe230a0c2c61b0d561ce20b3c13b0b3105865ff829681bb0bec47740c5818a05dc45840c582c2225c2638871116e22c400380c501561eec0b0882f115a03741a1832d068a235438481d10396126c22984d5099e18a43f887ff12fa13442a781890bd215ac09c850f030a18fc396850b0ef612da06ec4c7116e22c40b088ad1092037447e80eb0a5503760b08007116e031405588b1109220bc456816704f20bec19d84150536104403188d9127a03720b3c461077e0af426387bb115a059c14181b1051a226a0d8c49b0f761c2417581d108c6133c3c581b0851b09d4079887f11f60b142bb41b18a1e1cb209fc28d051e235435341218ca6195c08accb3198a3374333845d05b60dfc1f940c582c2225c4568115015622dc1f18161105e001c1b3835f109222c406284fb01262354471887f017e131c495836310c624fc24d875502710316458842b109204fc43183cf07be20bc38481b102de07440e2893f018a1b8c15e81210d6e06d407980f70866141c17682eb12761f0406088fb07c21dba090c4c710c6206c4ed81a70a6604821b1c6b707a1045608a82fb06c50f8606a863687b703ac41343d183a206ea1bbc58306ed058600388ad077e118441782bd0f76131c403880d0e1a1c3c0b08817102624e4358887710f6110c1bd87d70f5e12dc14982fb0e0208f21dfc70d0a690eae3d480cb0e8e193c1c2c8cf13650dfe2ef866519ae336422f837d994e1962053c0a711690de661e8c5086ef155c1494005963222c4455800511d90dd60978109118d0dbe4b08cd686db333c45e8cd086d32b6c2f58adc86cf22dc1a2834311aa0d96188846a83630c0c1b18662818b03140d88363848a08f21afc28d0f6505fe00b801302fd05f60be801308a90396072810112690cd633d83ec865f0cd41f643218cf619f2183c3350cf90b8622d83e485b7116c1df42d393be1a4215ac9df1851) (ReplayFast.packedGroup 6 0x5e425783e30422011c0a7804d00be176a026c3e305020a1408180ff008e074c0a78091036e01e40ed83e30422011c18e8255089e013405d80a501b623042ed807d01a6090c035818e85a30a0414280ff0122074c0d9408b85d2022c16842e985020a1408180ff0122074c13688b3050e06cc0bc8867095d022e1f18211008e0c740458254820709b44598283050e0ba2045c0cd0502022c1a38103045a113a0aac155009609bc484859884932c0c1244193832607442c7424984922c643084125915a0f0c09240d988da036462643679486152c2d5432f8c221fd40e04323916e0f541c641b18f2606c41b3417b82f6134a18fc5c70ec50c160f7885c82cf1664308405780ae22da090c121009609bc484816686070274568826f0c2a2ad40b34127915a2acc2e7812685e7058c3358ab50b9d027e33b809e81af078c0f7867910ba035a135c09d04d50a5e6008296856b300415a42d398020b4a164cbff05690b0e4888616852b24445f54271921a185a12dc90d17d5092e59c827084932ce42964223852a2c3a10ac2951621002e14a800a810b021458741ef810a2c420f1c0850015076612d863a8383096c323416384b62c320aac3930b6d04ee1c9866e824304ec2db4015802a055201ec01500790456471862a804b0114012408d811a04340154111860a0f1a087c1170c51039e0ff85ba813f19e404f40e1817e08a206bc8cd065d027e282832e812f1c3c04b409d827619ba04bc4970491015e06882d080a7026400e860f0b5d007e423884b003e1d3c3a883230d861a9201ec6cd0da1007e2ec801f01c209d442588b7007a235404388b510361adc30988b0807b03ac23988b0803f03842ec88431096211c4b587510e9e0a1c00f8627116e0cf413a803d11620c7c0bb88d50122025c21484c711ae03e4415849b057a22c40ff820f00a61adc35881bb03a2244c0c483f703060d4c32088b50c3208a411187eb10b61edc27340539036021c45a403d81f2119c15e882b122622c40c1838108e9007e07085e50bb2210c42588470e9625ac3a8874f050e238445b82bd156a0bf4042800b03c6290c09d80d7162219e46718b43179226e41838551161a1694466890d0c2e189c415857b11622c644d2852d17a21634169803d105622c40bb8b19093626e42a58a2f03c6290c2148ac704ea2d0c62c8c2f002a024c0318073001a0a343c182eb089e0d9438484c9013e306418982ff17ba07440e28233052e2f9407381890b1e085461d80d503061a8400f8c23186e014c23c882b197a205c4698c51122a0fec3578c4d08da0fc46638cdb0cce117416285df0cca335c6628cb1194e0cb43e881630c8214343b5872c80a722d419681630c8222e439685370d2a1a2c35a8622807b00f404a80f708ce11d407386b7098e26fa01ec82b116205dc65e842904ea2d0c62c8c2f0d9a08bc1e6820f02aa07b40ff8c19116a329c14b8813102e30ec35086a3007a025c249844f0e120c2c18982ff03a2071407380d509860bcc16b403d84ea08bc10781ed194e22d43668155183207bc45881771632126c4dc854b145e078c5218429158e316402987c106222f745f2809d17ca2c645218ac7007a2c6408c84810abe015c06a824a807b193c009810f14862b1c3288bf117e61cf42be803c813b260c161848100ee046429e864f0026150c2de810e80a708bc10781ed194e1b340aa8c19079a07fc0f7849b1372152c51781e3148610a45638c59185e027417a82c900a601dc115848117e204642d180131846198461b89151196331c36081110fae1eac4cf411188ca14fc38e86bf17ba13c43278c4d0ca211b4090401f8f52032c41a801f0231043e6178661122a232c66386c103420444329846d199e33443ba811510121c9a070c8b110721764421884b108e25ac3a8874f050e12e407c852b0c4e22dc07083b90c9103860bb842d0c860cf424b81c10a6603e408788b5077a15bc1d9882b09a20af40708875102200dc1668813102e07fc14c84c70fb20764181851505ea18cc11b80c70eae057c49244b9908e1d443a784d111c10766263850d03b21394126851d0d62171a0ecc1d9097119260bb842d0c860cf407c87a508260ecc1e983cb13b9191626388b88bcb0ce43a8874f1072094429145d98bb20ce445645d98ea21d3c41c82510a4622b2218cbdd17ca004a18fc2830675076e0ed831f0bb101a620382ec80cb0194034827b02ea1792153c431054d07261418438829b05340e4460995b62b7400e80a30c11004e37a87a8801b004c00684050691190e19e840c81971ea406589c50c9d18ce3e082f48aeb1c042ba42cd89060b32316c8b701920e6c16b462b8ebe261c117418b8a8e1ac40c54629826620fa2b2c6b30ac90c3e4568819061d188e2c188c289a722c421584d286ff13441bf405b83e6016c45a4615958e173c30a450590ba23320d6c9770a09068e0d681a30bdd15262a487b70a79187e07f897a8c3b07940b28762817b02f4323461b939222d21e3c1c3078e25e230bc67f0d0227145f4459987261662041c08305ad0016002852c8c2b2b4402543b5876a22d205ac3310169184e0bb83da8b1f1aa42c7416985920b0c3e086ed1161057e0af816908c9182e196833a8c0b03e4048824e8c0307140e788c087ef0fdc1c682d701aa20bc48943ab8b46))))) (q (q (q (ReplayFast.packedGroup 6 0x15be5ee88cd13420e1c0b08993004620d22b6cc2f184630dc44484bd0ee6161432984810991157e66883ed104222bc2434167915a2acc2e781668ab730bc16482fd082d15461268519099e13ec3cf84528a5b000c28c45218ca6195c1be451b99ae310c62287730f5a0db2283c5c91015141665883f7098609bc1628825036113c6043811486fb32cc1be4325916a32a422f8324834328bc0d0415199b6054212bc26d04ad0df665e86bd198a337411182e106fa06c2277c6110fbe07021ffc88907fe23c465384b908110ffe65883f7098603641ff44dd98460ff2269c8190b422032264cbc906e1130e65e86bc85e309b417844498446335c22444b988be22da25ac889097a1dcc2e286528853316420b43fd85aa0482052c13b0149085610a885c87e733141708cdd07f905461f9815086c712f46588cc519ba088c17081b10b4e335c1fc836310f10c5e61782d508510a9e18b82a6895f0b6c1d3449382f20dca192ccb119b60c9411184498b4e06c416243e78d3a1ea435183e6877711243c283ba87cf1abc611826f06f20f9a032c0650485002643d8008858f1204163447382e625ea22dcbd1056a0b2420b43a183fe07f445a857310ca0e82214c69b08b50f9e170891508510b1e17182c682570f9c09541d98b06161a0eac1d9132504ae0ea812a853b0b7c14e84f088db338c33344678ce622d222ec8f900d90e9e47c80ba81b332f445b8cdb19ba333c6688775198a0e9c06c445b8d46116a216c2d50d3a0de41ee842c82431a741bc8416809704843fa804a88131af420443ff84de0ffa214c9b70851116e3a6842c887f2f24138443985fa30dc35182a5085b1abc48a826f136e0b84214ccdb07f9108e34d84218e9a105e35189150d5e26dc204c26f19b60ffe16283fd8cce06c21fcc65919b10fc61f886ba87ef0fc466443f391961aea190cc3d18a50bf661d869e854b30ec62941e383c619e2137cd0f0d89088e687866c8363343c443400b87fe088c17e8ad10b3209bc58585a5119a26840b08c3b18a224544658cc71642264c5e88be50f52308c61b8c4d08da32c46628cdd0b4e177c0058679064209c4237869b0d461af422e83f308b634e200bc78f0361005600b8014809f013c4584289854a22ca01ec28900790e8e19585e684ef09dc369417b82f622c20ecc1d902c705540b1426b86560f5c1d141939056268a025c26b009503ee1e180fa80df0e943f588090325013e037804f08110f1e378873681d305cc19880e887470edc1d143998b9e0e621dccbd30862263a0ccc19908010b2661782c887630bfc17a42c98cc201b461d42b5985e1a7c34d8c3b05aa3064169406d859201b415a439b87da040c46143998566046a1c9cb1917ba30bc0b6861117a2140c5f282b5187619821c6c02313561fba178c31505e104ce13183fc821f164c063401397a62f940094023965e043c5964021804600844cb41178212045c46d401b826204cc46d40198032006c4cb438797920b4a066c0cd08d90e064598c1b05aa239a1a8c7eb05c503be1eb833d01dd0c8e211840c81df03bc06d431d93660eaa181c68f0ada18f2147c32d051d046e08d824885d326cc1d58c2285bb032c611429791aa113a0b6cb1902d9027652181210a96269c04e830505ba05644568ab302c60a5a0c3c1870e06093216ec66b04950a3e13c8417067509ee13d8114832720d40c9424b96322c84147824a80a7264c029824884b72c6412d88b085a72f4403c416d8cd605b2168c5a3019508ee4d8823a806700cc2904057916e10d402b42cb97a2140c6114079852a01e212dcb030e32096a14bcb19164222c41f0824b00a60a3e581861084b70924029899284af0bec3644165916605941fc4255877a1bf42e1423f838226cc5e483a90ab60dc203ecac700fa16ac02641db80fa076a0fcc4ef003e215a0edcac7148628bc2a585ab029d06e61d489ab0132265a0c9c2e30ba1036606c8cb082db2c841244105988631143b983a90f5a264207dc1fd047d01c65e8825a80c322c400080fb003e01c4078821302ee0a0c45b833d02da10e4210841306a616541c6891d07a6277426288d500c103ee45b88b304f2105c3054071916e0cf42dd88b7067a0edc082882b116205dc215800101f621cc085810d07620a3c28382a103b6104c04988b7067a22c40bb842b0002084c378838710be05b406a8313061601cc24d86390c02064c03881b883b71c34000828d0f85041608287c683a726cc029811883670c2417d84b48343152c0e0414f9486146c0264103999e1fa466840db877a0eca066cc2f034102ee1e7806d05a5022e45b839b011502960aa86151569022e06485da80fb2b1c181407982c20a5c036c9c517c901ae12b81f90471018e244844480bf074436181b280ab22dc10883d506560c8c02a8399086a1f7406a80570a3e01ac41585eb0c72074403183ad06a210fc46a805f09b9018e45b83d506560ecc45b83d506560c4428f80870dee2354175405f821a00ea02ac06d116e10d4031831104220154165828500bd01ae2d084551159018e45b806300bf0cac04388730bcd013633587df02c5011e05f8573116a105c16e4041916e0a141408047063a08441f1809101fe0134066834704aa113c1168040809b040c0e98281050a03fc13688b3011622d4143886305a2) (q (ReplayFast.packedGroup 6 0xc4422c8341067e24bc42f83af107a11d4128898903ca1adc37183c9103622e406385330e0e14720b2c8ad0d6615cc40c85a1093e079c223830f08ce208c41b824d0bea17e41e4856902ca214434c821f0f5e1ec411388c2829b095c45b814d116a0cac0fe802f0c72042c2dd414d916e00bc45882fb04da113c3198639093613ec497827502e603f4085887f115a02fc35983a11032025c22385bb09aa1fb43b0882d09ce0f2429340fd916218e40b980cf05f6113c497809309f62554415826d05ea18cc21a87d3077a03e42e8887f01ea261c07e80bf006e07fc0fb82290ff21fdc4e3875703a213fc36b402f916600bc17d82f0805f131465e88b7005e22d422f8ca911660b546178c1b145e04ec0e380a503de290c2a5807d0b4a078c5a188cd066a053421f846f0d362b1c1b3816d070e18ac1ee86af163222c41368c59069224540498095160626dc30b8583064a22b455981d3077105364aa88b2805f00bc67188b305aa30bc60d8b43145e04ec0e380a503de290c2a5807d0b4a23340f18335158e0d9c0b682c308de1a6c58c8cbd18b225545ee83870c560fdc4c78bc917a2140c5818582805f22dc4588435038e22cc17d826d029a0a8c3fd880110061fcc4bf859d089e18e43e0892f10ca042c06781730f86271c43f848d0426074405f82d700a206ec1ac86b7096200bc2eb416d96322c84458816d132600743b28904829b290c2a58a2f038e01f458c8b21027602940f785a503c62d0c4668335158e0d9c45982d5183630bc65e814d19c60ab44aa88b2855b2f7421f882b08de134c62c8bc90d3622b455a89a1000a189c5e8862b17ca0f844c780130f52161c08c414d916622dc15688b304da0d2404a809318b20b546178c1b145e04ec0e380a503de290c2a5807d0b4a078c5a188cd066a22c4151843f08de1a6c45b8b1916422b1c1b38cbd000a185c1c38b03029a329c3158583156a0f7448a81d5136e2f4c218898f06fa32c41c08cc502a2333c6688609117e0aaa156c14d11590aae3f582e309910a8e45b87d304220f54338879c838f2d0c2a58a4311660b5460d8c2f197a22dc517813b009607bc15188b51952117c62c826b1606338c585885d013e23342d4843f08de1a6c20b874d070e22c40e388ad15660e62151c8b3056e338c16a8c2f18362d0c517813b0a96290c02580d7060a23344aa843f08de1a6c5ee82fb18b22c644588cbd116e0cbc43288b3105609b417d88b1039603442d08819012e0e8435985730aba0bb4386859d012a0f2415182cf055a0aac0c7875f0aca021c2c9837503ce000c0d4432f915a2ad430582b316060e1c197862b07ee263c00989b3165a2cbc04c869306da105c65383d7810e18ea15bc8b1039622dc1eb83270c7224bc468859d056e197231dc0e911aa113a2e8c5d1064d162e3af858a8bef17dc24485e0829b20644a280970e1a18e41e484c104ea053436c4639864e1f4c46a45d1877a13f2257cbdd095d11764d0845d08b516a645988b7010e0bec1368917116114162d48900894f108c3ba84a6853b0bd4175818b912a224c6178cbd116e0be417f830908f2062c14e8428894f2f4c00982c908460fdc6678cd1111220241b542b98e9a1ea415c83f6866322c40e588b701a210d426388650d6615cc40c8097037a063431f80730c4218941e484d10fc620b400080e5073a17441098331094d06f60bc81bc8987140c18b4449893e1b62082c10501990a4e3eb87b7052510261668230823728bc0aa8b0b1486269c08d43f7922a0fec28285e708110fce65983f7098632f41f943f187e2112218bcc2f062d10b645b8cbd08be10b20a7ca2f02aa269c0a7462b985e0b543a644b9945e290c2a581c0870330bc1c043f3998a337411182c50362169c66b83f90eea195c16a818111650f8648a840907f612e465383f284972c6459083e10976092a1f9ccb107ee130c1378cbd07e5183e30783a8881324541fd88f1081118a618889f28c4f05841698021003615f40b6460b963228bc0aa8a43134e058c30541c790d603ac4bd81c711a90f1e415849b0f760f1a311c8b7197a117c35783248c3f1acc2b9863e8c2f071c08a461583ea0452158c2b10461149629284790c0220ca1f3c16107cd184e497873a8c2322dc10883e30bb5030e0e580c2883322cc1bd8418892b017c22941d5936612ec08c4131960616da08dc11b0b9e12ec55a81d4821304240988550883f125411844118822107c32142c184260b02307c0210af9106620c85f08c172c84002432388220c8a2f3c4b9194d155632a85548bcb0b541bc45df85aa1a722ecc54b148628bc585804b03b5174646a861e88bb30bc5e882b505a62f9420b87a90e9a1dcc4cb42f7880a0bec17b442397a6004c22e42af80f2108a144c8b305120abc2ce45c98e9a10a20f4c09511aa10cc0f4404581d6011404a85168b8b0004299459d85f61672020c04113ad019e18c80668b5f02140f1425d84ba16ba18bc06d062e197c21c45bd81220c64238430d861a0bba105c32b0746042c18886f705d6082c46a429d853a1d32248c319042212420b3cac702cd160e51785828b6f2b1c5178ab50b3216322d7c03101f50d9e5178366879f16fc1e745ab8bf6108222ec45d0ab51656049809509e1163630887df0341161e010801b0af9160e521854b0179) (ReplayFast.packedGroup 6 0x201c405829d078a0a041a3875f08e6030c02884fb0316034c0cc8033046d0126563804903aa2cb45978023135602645e9869306d60db4157409b810622b2046c285130a13c437187d504a20f24495405d81d6072c1ed81b702e613ec1a382f5013613644d8805c810720ac2d0891b012e13a42ae4049994e306462c8bc9185e2f4415a82d3052a01246218c450ee616143d687a70afa0db427c831d0ab501263a683f7082e22246678cd10c1230dc3f584f905d1010e61782fd17a211745f28775106a0dac15c40298b2a021c23a88e301ee03cc0498628803b028c2d540038006053401788b7003a000c0488315116e22c44538075039a1bdc4688491008600a423d822d09c100764588075086a0c54048834b10ce0ebc26385f10946073446882eb11421bdc0468579049e031c05081a7138612941608716800713145a18003116a22dc22f8ca90a96290c0a68c19005e30bc65e8a2f027609ac56380a500fa07bc2d281e3119a0cd40248bdd087e11bc62c801d005e000c45a804918b2053460c8a2f027622dc13580a503de152c521807d0b4a078c2628b43119a0cd421f846f17ba2b1c1b3832b076e32a46178cbd01f216ec1d983d3079622c458c816d070e2c0c17e858d0d46165423a844f038606fc17c822b09660b7c5f88bc913661d345e88431075224544db80cd0c4500764568ab30b9e06445e482db17a20ad435186af163204642188c23059230dc48a89b7003a0c92024c20b116d007608288888007126c0178867029a13144158123116e00bc0a68165116220ac262849b10ce131c07c801d02f218840248165003a189431084d102f203e445b802f116220ac26282870e9e0af42998003125e184c05b4003829a30640b28bdd116e00bc517813b093e2ad40aa8305029e269c125854b098a2d0c3058387185e035c21f82db074e0bf400e86250e9e0af4415884517922f44310883904a214cc14384d102f203e41de8b191162316424d88670f8e0ecc5638037160607fc25c850318460b2461b891507f602dc049808309e2081465380030ae2068c30c408396062b1c45b8435005e20ac262849b10ce131c04988d509e2033c43f8ca7017e1b740418002809301244978613075e06d402f8989111e07940d286e309ca14cc12a40499792189431084d102f203e41de8b19116200bc62c84c5168620ac24d8bdd10ce131c521814d183230bc45b8a2f02761f1c1d98ac7014a076c01b8367042a035c0ff888f049605b444681b3075e1ec421f89a1070e2f4427d8093012a11bc27882fd194e1a8c07a800105020f2415e82f50c66126444585130eae271c0ef8511046e01243a286bf0d96119437c85c709be0d5207ac02f10ce0ef407c83b3006e07fc45b8095012613c446f8ab5194e1f1c5638c59098a2d0c415849b17ba131c2a58a43029a30646178cbd145e038446a8b030fe61fe4067887f01ea12e405f850303aa1b7461182c906d620d461b891511120ea44db8520824722b435985731032168424f809706621e6c18785f9017a188431283c909a21f8c37186e1128a22343948893112a171a05ec5f9093e15cc43384c708921e5c4288893112a187410f816a816f017c17587c1138d020e1048082803b03e41de88b7005e05340b288b1098a219c263812301f222dc0178165116220ac262849b098e0a1c3a8874f057a071c00e892106820cfc497817508ee0bac0da805f0f82031c40d8537016d00760a68c1902ca2f7445b802f145e04ec24f8ab502aa0c140a789a70496152c2628b430c160e1c61780d7087e0b6c1d382fd0ea21d3c15e828701f20ef458c88b118b220ac43384c714861f1c1d98ac7006e07fc58180bd03aa2f4c2188c23059230dc48a83fb003a021c1028ca70fb2000c3f988010c360ed441c853303d60b342be82e3030213242b686530cae0fca00ec02f077a059407c83b3006e07fc45b87c7098e13140a688b1038e1d3c3a882870936219c3af801d0fe6200407083af05d6017c3e0815b0f9d007645b802f029a059445884c7098a071c3af882b0e9e0ef407c83b3006e07fc24d8867003a1f04096875f0ea21d3c15e83bd1056219c26384fb0126235417384f104ea03d43ec883909a2222c3ab8263046d04b61d781b500be14340d3881b03be14ea00ec16517ba152c2628b43116e00bc0a6849f156a182c5e48bd117ca0ef407c83b3006e07fc1e583d30f8e2b1c60c8a2f02760554182814f134e092c1c38c2f01ae10fc16d83a705fa0a1c58c88b118b2219c2638a43197a0bac17a8093012a0be417f822b09e212cc5f88ca70f521a8c61182c9186e24544db86bd16061f6411f856d0ca60df41b1801d05c9048e42886990142089c3f9812d125e0ebc23a898903ca1adc3718645018e206c05f87070a66048a096c0f9077a22c44158867098e22dc1d9803703fe223c44681b3075e0874049809501c204b42788001050222141da86330a9a07ac02487c2800732f44db86bd005e127c55a8c59098a2d0c2a58a43185e28bc5e48151188631143b9818106d61eb42408991000626ac1fa836282a332f44db888919620df4662865702a2194c6678cd10c120d441b840e18ebe024c46a84f101c221fa0e3c0f904a2025441c84750d6e04d20b2c14d005e22dc458805510ce059426288b1086a084443384c701f2))) (q (ReplayFast.packedGroup 6 0x2c0c1c94005807622dc00e88b51162000c00288970b2a2d0c21a8b19010e00bc43384c708be32a46718c2f197a28bc09d8315006a01d43188469135207341c58ac7014a2c0c07b802b02f215e460c821501ae2c2c18d81a7018e233459084a3094a10fc2cb836b08de264c34d83870b9100ee00188b7003a22d44588005112e16545a18c591632021c0178867098e117c6548ce3197a28bc09d8a430a9600cc18280d7160623340378ab50c16070416180510006001444b8b43145e04ec521854b00660c1446680d7003a00bc45888b7116a16540378ab50c160b0c58c8b03038201e40018005112e2d0c517813b1486152c0198305119a22dc458801d116a021c2ca8b0301ae316458c83c3005e219c263845f1952338c65e8287108a010c14388b70b2a10d41e1808704220c4424782bf00e6238c278802d0076145c03582530116090a021c2eb17ba10fc185831300862ad430581c1095e0b6c21181d513662b1c25080eb039603a43dc863f08ea11dc0e18251005a054c4a5883880f3316443384c708be32a46718cbd00ae25541d78ac7183207940ea846f17a62f2414a83ab00f2156a028cbdd095e0b6c21181d5158e03ac074847700a225ea037c82b098e1684359833900de05e4312870909a2141c119406f8c8a17341d784448087025c19c8838800b131445b801d116a22c42ca8b431632117c654800319c600bc6178cbd145e04ec037803500ea073456380a51606234410a80d716162334590808517ba00140218003005e168421e886700f9001621f8ab50b3200142578c59011e30641c382fd08721a8c61186af002609bc17081b10cce336c4db89150e9a310c62287730b0a1e9c1634085833e1242037c003003a2d0c58c88b7116a117c6548ce3197a28bc09d8a430a9600cc62c830501ae23340428ab50c160b0c58181a100de021455a8a2f14862c6445b8003003a2c0c0d08b430276152c0198305119a035c30582c318b222d4458845f1952338c65e85bf00ae25545638c1903aa11bc5e98295062e1ea45e485a280df2f7425782db179201ba042c003005e010c21e88670b4201f642786250705010e45b801d116a22c42ca8631000600bc62c8b43163222c445b801d116a117c6548ce3197a28bc09d8a430a9600cc18280d7119a010c55a860b05862c0c25c8bc917a20a5405d831700de2f744e280570f522b1c0ea85a280df2f4426140438e9e1d4415e8339070500760018043115a168400e802f10c6024441584c7093e1acc2b984cd088e240441b870d011e0ebc4e183c9069901762fa85f9063d010e01780030086218c44b86e90e1e1c34226870f030a20e2021c01d01222d0c18a802f10c6000c6718cbd116e28bc09d8c5905d618c41c58281183222c458c8035086a01d40e6846913522b1c0528b03033e15e40bc821503de2c2c04f84c717ba0ebc2c88645018e1b6c4668b21179226240f28ab50faa12941b482710b32329c2b7824908de010a01ac8b1039a01d44688435062a075c0768034803b131400e40599686152c5218a2f0a062c0c0e0404b8b1613c2024cccf19a21dd403740338096029200ec003005e0164001802f003a31645ee88b116322d0c2a58a4319c630bc65e8a2f027600cc60c805d0066306401784c70006007462c8bdd163222c45a1854b1486218c6718cbd116e28bc09d83310396012c0758ab51606035c4d3860b013a1634161838705b612bc0248ca70b2a021c074870900a211da02ecac7014a01f41b3821501ae05b412582c3070e0b6c25782fd1606020c2c68ab503aa2f4c00982c918460fdc61b838d0ad9016604188ac80a305e40168517026e0492024cc2f05fa0124611801313662cb4597802313560264349836b06da1082024cc2f05fa30dc19084a707ee105c4d988890eea26ac1b54033800600bc00e8c5917ba22dc4588b191686152c5218ce3185e32f4517813b05aa0bec0198ac7014a01f41b3821501ae05b412582c305b612bc34d8b030106163455a81d517a6004c164806d07ee0334024855b194e16542274049999e334430483a5055500ce17d82d5005e00745ee8b1911622d0c2a58a43185e22dc517813b0662012c55a8b0301ae269c305809d0b1a0b0c16d84af0d360f5c581815917ba2d0c653803317920e4a019c00318b22d0c6718cbd116e0fdc20b8ccf19a21dd440483a50fd620d417189b3002603345e483a8803b000c017809b005e255418888b1116e131c00e8595005220f417583af0d6e023200ec003005e255460c8b43145e04ec58180850bb2169446685af066a22c42a58083156a046c161846f1632290c0e08c5919c630bc65e8ca700920c4445b88b1086a00bc2e981cb008a007413986250c5e01dc02c887c803b22dc4588435042203441f185db039603ac01f8045194e000c017895518322d0c517813b160602142ec85a5119a16bc19a854b01062ad408d82c308de131c62c831119c630bc65e8bc9056a0b4c00e854500ba1adc019870f0e1a13441e4881a806700bc45888b7086a08441888003098e020c02281cb01d603441f1803f0bb632f46178ce318b2255460c8b43145e04ec58180850bb2169446685af066a152c55a811b058611bc5e482b505a600742a2805d038606fc35b812b105600cc24d82bd0bc6000407284770e4611cc27d85388067) (q (ReplayFast.packedGroup 6 0x4241b4405385f20c32022c4fb039601143dc870902f2014c3af405d8e96218c49f88190b421acc02f86e313122234284805d0bc1017e26384c080a7206c2e2404f92aa22ca01fc003007e16f4271830913ae0a1c459886302fe24fc027803f116226a40cf81731141013e45685a10ec615cc187403f80a600fc4568083009e082c45b404d984619541bc804c809f00fc0018053115a168440c886300ca1acc2b9837509aa017c23387290b820f240a08689017900fe0298067156a00fc00185b9168628bc09d8a430a9600cc18288cd01ae058c4d3816d058622dc458804f183211bc5e482d30d3a2f443a58863127e2c643dd849b00ea22dc022801c80eb2b1c03c8003116e22c40278bc9098e1d2c431893f1832115467185b918b22c645a18cbd145e0de448a83fb07fe195401485950d6e0ebc581817f00fe0da44678370807f329c0338ab500a6218c001874b1792255460c893f00ea338c03e8a2f1486152c58c8067156a269c01588b1160613bc45b83e301d6072c068803f054e01d4671800300a616e45a1813b00660c14466816302da2f245e8829501ae0b0c05d82d318b222544498cbd00a20484611831d086a23d422084a10b2e184403d839f0cb501f65638a2f0a96290c0b18b430066269c0b6813b060a23341698bd1052a035c16180bb000616e40158c59112a224c58c8cbd0f76126c028812100f3308c16881190eca1d6c28c40758006014c45b8459068224bc26388630e960864188862906360944039c77f022501ae022847680a3126c3dd8ccf19a21dd4028849b0f76333c668810307da1dd405187eb09ce1afc1bd839b0f5e1cfc14940678006014c3a58863116e22c4033804f127e131c35981bd0a52118410c80970f76126c130855080cf255400180530e96218c49f85a1103222c426386b30ae60dd40de852900ce20ac3dd849b03461542033c3db0c7a047408f81ad0f2a012a02fc81910c61184359857309aa14a4233876112621c14126848504c1014e4aa88b2809f003417d861501ee0254016851708e2091c07d400d81260032026c88907ed00e645688190d6615cc1d083330476115a01ac9cf0de20132015c02b000600d401c88ad0e9610f4230809709a208c437889ce807300ac0018035116e017c45880530072073418c8091115a1acc3a5843d116a219c263846100ce275c26b83a30cc6043422281e5091212144638231000208bc181804e80cf1d2c21e8056807322dc029802b00060c64048805f116a00e401a88ad0e9610f402bc5a108c20e0a029c5bf168600ac0018a2f027600d45598155060a233406b88ad163222c445b805f116a117c65485b9197a290c4d3854b05e631645e48b2104e2014c5e88295079e255460c8057158e173c08c85a307ce082c671405780ae22d2025c4370c1900d601a805f116a00ac001874b087a11843dd84d10f861bc429982bd0462222c43384c700061d2c45b884d07061de407c832b08fa039c30640439162012c0cf81cd00ea021c278828501be23444a68258806b00ac001874b087a017c45a88b708aa0f0c4588867109a154c21d887b10ee05e4435804308c2219c263874b0706134415e84ed0de2064c078825f040e00d411c8309129a26c43c78445044a27a202fc02b0006017c3a5869900ca08641e44065915a1acc282405f800600ac3a588b7087a1a64487862500ca000c015874b11621a640bc89a9000600ac3a588b70d32243c43b887b0c4a05e421e805e80cb1344033860500c9019e31282190462134443b887b0a66125c03387bb0e96219c458843b02f2072c06880eb005e086c0c686ff0d6e01dc29e85490a8e1f5c42d819c80cf0fac40889cf0d7e216c3c3854880870bec45b804303fa14c411e840505ea0914120808a80bf1eec10c84d100ca204429983bd01f2204c40b87e70fae24bc02f889e80cb14d447040518fd614b2026c461083d00e619583b70fc2043401c404b812207d40cf827b00cd010e1e182fb03ea20ec12e806500771b1c08a40398746042c17b402b8056024404788b2806b238437889cf0336064a017c0eb077a13f42ac402b963222c400184610a96290c4598a2f0072000c23088b3116e0a8c01a88b3054620ac24d800308c20bec45b85a1005622d4451820d0c7226c413a810b019e05cc05880b502ba00ba01ac8ad006a22d42ca83268073338c01c8955006900e645a8ca9007222b455a89a7160613bc60d8b43145e290c2a5803302760c1446680d70c160b0c2378b19116622dc62c895517ba0e1c2168c23002607545638531003900e623088b30b420e0c31085cb051100d641585630c4213441dd89cf0f122132017c2630eb900ae415856310321884268844a803b021c45881cb0095000e2628002800b015c5634003968628bc09d8005024e07bc0f1801d115a1acc00188b7116a021c0178867098e117c6548ce3197a2f24183802b062a024431885f3071631641428c1911622c64182843500ea07344668b0311a209c458588a108de2c841d7831b03ca128c171899317a20b4c14a855b063a059c24980ff031e00e4087402b968628bc09d8005024e07bc0f188ad00062f2418385cf156622dc00e88b508be32a46718cbd1486269c2a5804d18b21694466827111622c640b68bd1052a02ec22d82b505a210a408c8ac700ae) (ReplayFast.packedGroup 6 0x316444a889317ba32f410c893f057a2f245e8802f00b20132009cca90242308c009813103a90076018804f116e22b400d83c31162219c26380eb0396165400e897b0f7200b42ee8179026e0a6a01dc8b70036013c45688b105f6165422740258036001445b802b000600c43a5804f115a20ac24d8867098e225444987bb1006200407c826b0656273c397803b0b761bbc378850f03fe1afc0d9888d0f261de438081130dce13dc445401b968628bc09d8a430a9600cc0f7804f156a058c2d288cd000a2f740158003006222b430582db03c60cd421f84af10562c64458886708c2316444a88930b7232f445a8ca704320af45e48bd100b201b434e86a30036009400d8ac70056000c018874b009e22b462c8ca70b722d0c517813b1486152c01981ef156a058c2d288cd000a078c19a843f0c1612bc45a821917922f445ee82db16320164036869d0d46118415e882b0936219c44a88930f7632f43f988010a9e1cbc287864d0d7e2c0c2db81d500ce30941bc8915136e010445b8031009e22b407e40419832195444480d9196233141f88cd10eea0e6c3d7863503b100966718025005e30941bc891507fe195460c82fb18b216e444a88930242014427d826d05d900be5638ab5115a152c5218bdd168628bc01781790e4a2c0c43b85b700ca17f40ea8741075100be563849b0f76152c5218b43145e017c08c83a917e22fcc08b87410e8a143c2a886bf034606ac1bd844307dd0096415849b0f76153c37787f10f85006e45b802b000600c402788ad156a152c5a1860b000a22d410c8bc917a228bc09d8a43006607bc0b185a5119a2f7416d8b19116201640368ca703c60cd421f84af098e118462c8895112616e465e80eb03960104028802f000622d401588b70062013c4568893000a225410c80eb1162072c020805116322ad458184b901a2152c5a1860b17922f44517813b148600cc0f781630b4a23345ee82db00b201b465381e3066a10fc257849b10ce131c62c87bb197a009467183fd184a006c415849b0f76026445889ab05f6072c227859d012a0aec1b984930ebe1c940f8878900e608f200dc9b30752045c00d87410a3204bc2b881af132214bc0bc84ea805f3064611812119c60ef4017832909fa05e40ba89210f72094415840738a021cb2032cbdd023206e42644041898e13ec27b853304ca1ee409a4025916e09ac0124031945e04ec521854b006607bc0278ab502c616940f18b43119a0cd4002843f183611bc45989a7115a2f740158003197a22dc62c860b16320e1c01888b51952117c581858d008222dc01888b5009e22cc45688b105f603a40214041958e00ec0ea8ce300261372018ca2f0276290c2a5803303de013c55a81630b4a078c5a188cd066a001421f8c1b08de22cc00188ad0c160e1c2ef8b19005622dc62c88951126269c5ee8cbd006201044598031009e22b445888b705f603a40214041958e00ec6718bc917a2016461185e507ee1554581858d03aa0ea45f9801b0c9a019a01dc8b105f6200419589cf001a084c13b803a80632d0c517813b1486152c01981ef009e2ad40b185a5119a001460d88ad0c160e1c58c8c5903c60cd421f846f1166269c5ee8ca700ca2b1c581858d03aa004c61180410056013c4568c59145e04ec521854b006607bc55a81630b4a078c5a188cd066a001421f8c1b08de22cc001860b070e177c65386a3197a2f740328ac71632269c581858d03aa004c61185e5122a26dc35e849b1056225444987bb100620041de89cf11ca1bbc326850f0d7e00c466d8223058a06c42d38cd7198a32c42aa8bc900cd01066718bc90081019e30783708063040c1cd85750e7e00c40514065994e2d0c517813b1486152c01981ef009e2ad40b185a5119a001460d88ad0c160e1c58c8c5903c60cd421f846f1166269c5ee8b03004a16346718bc905960102012c04f115a03ac01588b705f6000c23087f30ff620041de8329001a13f4490851704a200b401286f1046208d430d404f800a013c19c8003006901062f285df197a010445b404f916e000c00288b3007222d401a827505f6010a01cc0350c42040424d882b0b420bec1d086b308c21eec2b98865103200fc31b81870dde1cb439e823d007100d623084d10069010e043829680830ff41fb80490aa900fe35985f6800b22dc01f88b5000a275c2de82871166131c4338043005622dc01f88b5000a16f4459800310ce138c4eb8287098e25343c783090b7230645818c59112a224c22f8ca9163222c45a18cbd145e04ec35983390b4201040f280911352067c234817900021c4c0f0848901510106093830501ae2c2c5e488cd164209c423780290fe62054671812913262f44169812118460b444d9804102cd010e02188ac805322cc2638337028610ba002c005115a00fc0328867098e000c3a588b7116a22c41888029010e1654175890306360a143bb877f0f020454392851702f2127424a400592aa306400180650b722d0c517813b1486152c0198305119a035c58188b7007e22d462c845f19522c644588cbd179209c4027846f19c60014458803f116a22dc032804f0b2a01ba002cab3134e12e412d8bd105a6048461182d1000a074a032c9551165013e45b803f041622d201fc003009e1d2c431803f09ee13ec2638311043201cc18d405f8eb6)))) (q (q (ReplayFast.packedGroup 6 0x21742628b43119a2f2400088b312aa2f744d080d704e230bc16a8c1b084a316400188b711620a3c65386a300260444141882b02ee32f4269859d001a05bc55a831306160254159860b0d9a189c3cc8323002218ac47189150a5614944db88f30d5e01ea009c865000620ac45888b7115a13d435988190ae6134c24488490012020c4594009851e079c0d48374800322dc00188b1001216c40bb8013116a0a3c45988670b6616b420d84c70b4222b400e87bb093601142da83611056118415e806909a200041e386f101e201ac0f4825f005606d411e81a506120522004c035116e000c00e88b1002622d414788b302ee1d2c43384c710561eec24d84c508c20024022803b0052005c45b88b1002622d401d8461078622cc263882b0f76126c001832d09f6025446a8433000207b40f9821302ae12a4396870f071209841268263028e0c2411e401780561c240e582330bd61bac386870f09a20f240c186450d6e1ad4358813f002e1e0c2f84029916e00ec1e1832d0856017c0f4802b0e12014c0e581c50bd603543b78395072e1c7c2078028806b22b435988b7000622c400988b5051e22cc43384c7006a007400488ad116e000c4588013116a0a3c459832d02ee1d2c2158867098e20ac3dd849b009a22b423088b7000622c400988b5051e22cc004874b0f76074435f8365012a07a413a817b09a2148c02b80770b0215fc378884102890136229807700e6163c2f586f30f3606244b180d5085e109c3b787b10f5e0e7422188c30d2a0fba01ac0350c42159c31f403997921e62015c1d10d861c22009c013105600743dd849b116e000c45884c508c221940bb802b008a01a401c88b3098e007c10c893f00ba00e445982190006007c2638461005601a400484c51056126c2b8826101c613dc38784990706202c4498849009a204c0c481ab0d7e0d341bd8515096d0176126807903a2072c22984870a7604f4310856b0e5a1dec31f850b096d00e6001897d09f600740158003116e22c417d827905da025400686cd00ba00e40e583eb04ea004446a4039800609e417d82f505da00e445b40798a8a22c42628177105610ac38484fb08ca01dc2a080730c6e13440a54073916205dc0e583e480d316b41bf82bc80bb000c26288b7002622c40bb81d10e120bec13c803905e9011609781088073025404986cd00220aec0bd88d48057000c26288b102ee21940048461002620ac4aa88b3098e007c10c893f057a017401c84f709f60114299826107921c242b5894f049a181c301802b0c7e1ad428584188073007423089551166086415e88650006007c49f88b102ee1eec24d88b7085601a423089551166086415e8003003e131c4328009098a004c415849b04c2038c387888b0706202c449804d10260f140c48039009501a628c813909ca074423285410c6e134420440398d7e0dea009c8ad1056000c26988470026255401c40678d6614a202ec955000622cc00f8013098e21940048461116e22c4215879502fe0f44033894d0f6207fc37184f709f614cc02e823d018a0af403486630c6e090438d4067800622cc00f88b102ee007445b827d099e150c3ca83d108ca25340ff87c106be08f417a82ef11aa100420380f30165004e432893f1166002445688190b421acc2b98073007e17044a1807d002617d42fc84e5099e13cc0b54041963222c400e854b148628bc4568ab303a6019a00acc19116632f445b80150ca630dc25e82a50eda24544db86bd0082014466b848b0cad010635e805b008100565e48014809b22cc43884c71162000c0bb88b701a210ac0e5819508c2211c424893f0c3e22b438483db0d6e069c06384e500f220fa020c04d00820b82028c05100b60104162804d19ae179c1fc408b9056126c42a88e480f702b403d408585ba30dc1528915136e016402082c5009a335c25a876c80ff000c14188b7116a021c46a82eb06160c4c1e188b3098e0cb400f8043075e0bfc44780a70e3e0f041488403036901f645687630406093203dcc3700b22224020876d058a335c026407989f6000c45b86451036114405f848302fa09fa03ac041009a0b12039c893081501b64d8870480cf2f242cf82dc80bf0f7c0e782a680b73374236405999b611b2028ccb31989013e5e98294809b338c2f6404199c619a201ec46f05f900560658c248023004400a403b82e621aa004c7bd001100c6008803c805f08bc02d87be805b0cf422c402b8f1e1ed43d78376805324ec1df402581f2036a00ec0ab0005006e45688b310e215cc22389c30c79004e45688b3103221c4014400589a22512001c4c5003622b400280030026188401a4013804a000c0098867098e1d2c048801d0e49009645982fb05e2004a00dc0130006024400d88b1135205cc0bc802511661d2c2638867003a1c92012c53101b9006e0098003012222d443288b1135205e400d874b098e1c9400ec3150efe0c6a00dc0130122023c4594013916e000c018804f115a316400285b9145e04ec521854b006607bc55a81630b4a078c5a188cd066a10fc5ee8cbd1632182c257801b08be0094671803b18320e1c00e8ac70026007400180310b722d0c517813b1486152c01981ef009e2ad40b185a5119a00140f18335087e00ac3a588ad0c1612bc01d8c19070e1a740128ce310562c64458886708c2) (q (ReplayFast.packedGroup 6 0x742a58a43006604ec00885b11686035c0f7885d119a168455a88ad0c160b0c00188b102ee22dc1968283054216d449e81c90826165438481cf11e6041c5638b19160612e40ea804f02c200f40da802b08be22cc263895b085632f424d81a518b20bac35183110d5e2f7401c80ad186e0a9448a89b700b201d466b876d11120dac154862c802730640008c2f145e00742a58a43006604ec00885b11686035c0f7885d119a168455a88ad0c160b0c169803d00060a0c45988b102ee32f445b826704d2008400c81170146165c2fd874d122a0fec357803f002216c45a185a1156a2c6400e8012807f0b7461b888911e2016403a8cd70eda329c19681c90b2a0a8420986010e11004e4d98b030971004600188b1003a05dc0008c2f145e04ec2a58a43006607bc42e8b19197a22dc2628b43119a035c4158283002222d4654845f0392021c1478b03083a22cc60c8719098e007c62c8013115a2acc2e786b3012e0acc1248bc905860b4c038803d0d461abc026831117ba0e4c48a89b700b201d466b876d0082011445684fb11aa019c01f4045808a0c24176404d802622b445b80031162004445a828f1166021c0bb81c9065a0a0c17584fb11aa013425f851f05ea0d3c1a9898d061201b2026c01d002622b445b80031162000400888b5051e22cc14182eb09f6019c65e845f1952316460c8c2f145e152c5218033027613145a180d703de21744668b1916061c6455982b30b9e09241618bc905a600f435186af09721acc00f84c702ee072420e8bdd0f32005c17a404580c60782020c3c910921c34403403f96062c6400e8ab3097222b435984c7000622dc38985d5030205f44448ac7008230da00bcc19061211fc0f283850109004e45b80031162000400888b5051e22cc00f84c702ee072420e8413065a0a0c415849b098a10ac2ca802b00de0bac38483130616072c0e285e90e3e03541c7800703fe06cc1764011803a004c00b8011005e2f74001801f098e2f2443284c5168622c40bb854b116e020c55a860b0f3200fc19683450686329c46a804508d500fe0088c19000230bc517801d0a96290c019813b098a2d0c06b81ef10ba23345e482710026005c0178bdd1342000c0418ab50566189c01e860b0f32007c2638c5910ca0a0c415849b116205dc45b842b163232f42068b03097201446538053000600fc4248893112a1f0400e8001002e00440418ab5163222c40bb84c5168621945e48013003e00bc5ee8b03097230646178a2f0a96290c019813b01ae07bc42e88cd04e226841598627007a182c3cc84c718b220ac24d88b7085632f465386a3008a13ec02b84fb000621244498895003a004c00b8011005e131c432882b093613144588177116e1fc42a7805b04ea03cc43f84d1017e15dc26586410d6e06b402681ba80b713ec001801f098e0074141882b093622c40bb88b70856235444d820f09b607fc05c861b076a139427384d108ca074436a80770a8212ac03985ee80af202c3e28813071219344d982dd186e0a9448a89b70d7a015c06780f310fe02fc2bb86410d6e057c2b083db091a1baa02bc4fb194e2f74001801f0002316400e8c2f197a22dc46a889b09b607fc0fd87d901161afc2e3839b010900fe00188b102ee21945e48013002e007c0088083156a131c141882b116e15ec403881710261c3438783c903f200fc2ca87830c9500fe387870d07921f0458c801d160612e460c8001185e28bc2a58a43006604ec2628b4301ae07bc42e88cd04e200bc5ee89a10566189c01e860b0f32000c00f84c718b22194415849b116232f445b8ca70d46011427d805704ea03cc43f84d10aee132c35b86b107b606ec56381d103aa157c01f405789f6000c00f84c7003a22dc46a889b09b607fc44781df043a1f643d785fe80a71a8c17a83b105d60be41848093012a08040f283cd018a09d406780f310fe02040ee80bf05c615f406089b3072624544db86bd00a621242bb87690d6e02140dd81cf0a49014e0088c19000230bc517801d0a96290c019813b098a2d0c06b81ef10ba23345e482710026005c0178bdd13420acc313803d18b21a8c3058799197a22dc1c180150c4a132c024808480a30a0c45b842b081a16541ab835d00561c2406281cb032e0e3a026c1d110b1011660c8001185e28bc00e854b148600cc09d8b4301ae07bc42e88cd04e226841598627007a3164351830b06261f04001828309362c644588cbd116e00ac22787830e121d4c17f81e5039607141b48ac708f2046401fc6af010900d625e876d00a2016c32b851b00e900be001801f098e00044328283116222dc108831106ca0bd4145809506121b3401782010a3e020c06240118006005c00984c5116205dc006c00302220bec00f8283116e22c4215859d001a05bc0418313012a1b34191840d00220a64471822f018a08f429580cf071e02bc4ee4017802628bc00e854b148600cc09d84c51686035c0f7885d119a2f24138800118b2000c4588177185e32f445b88b318360a3c4aa82d5084a329c5ee86a31342005c55a82b30c16189c3cc862b122a26dc35e8029851e329c08882d518b20a0c2ce800d02de0c4c18580950d9a0c8c00888e30a561494479807a802f000c00b88491166219445888b70d6620642b9803f0011005e517813b003a152c521803303de) (ReplayFast.packedGroup 5 0x13943878260800f22cc001801f003a22dc000833d004a00dc0ff8bc9111e1ebc3d88867098e06cc446802d0936131460c88b10506113c17a863309f616541858ca711be001c04a80f90426083c37d87f701c1001e003800b0ff2201438583b507b2022c10b800c801730bc45b8003000200b45ee80ef003a152c5a18ab50c161e640568c37067a0094417849b03be0a0c62c80f9116205dc49e83d307962b1c58c8a43197a28bc58184b903aa0ea432984bd0eda002c0e181bb03a20624273400b985e316445b8003116210ac58c801d0a96290c65e8a2f05be277416c847909660a7c0b48cd70d9617f4005400d8442155a003c49b116e000c458842b17e22fcc00c81170e8a0fa44c1816913221b2c0134001801a2f2465e8003116e001c45880110b620a3c6538c59145e00742a58a43006604ec5a180d703de217446685a1156a22b430582c3000230bc16a8c1b084a1a8c4aa83870c5624544db86bd17ba05dc3cc8028801b000c45b8007116200442d8828f116a05dc2d0800d1159001e4588003002216c40bb85a1115a16d445b8007109224f400b8c19000230bc517801d0a96290c019813b002216c45a180d703de217446685a1156a22b4003860b0586000c5e482d3007a0a0c62c87ff0b6622cc2d68839116205dc45b842b163232f40178bdd0f322c0c00980ad097230dc152891507f60054653859505d61f043e18213065a07241ab835d0b35005e45a803b00fd005660c88b3136e1af401a8653075201244d98059004626ac03a836b06dd001e45988670042000c00885b10b4222b445885b502ee24f400082831166219c26385b30b5a20e44ad88b70856126c0178015194e0cb40e483c30b2a0d5c1ae810705d600ac0da80070f820c4c18581a507220774207821301aa03240b881330e59005600885a1156a2c6400e8bc917ba2c0c25c8c19000230bc517854b148600cc09d85b11686035c0f7885d119a22b430582c305a600f43cc8c59002602b461b82a5122a0fec00188b1002e13ec0838ac703aa0ea400a4017983200046178a2f003a152c5218033027600442d88b4301ae07bc42e88cd0b422ad4456860b05862f24169803d17ba1e6462c8013015a30dc152891507f62c6425c801712121d6c25d81d5047e005200bccbd183200046178a2f003a152c5218033027600442d88b4301ae07bc42e88cd0b422ad4456860b05860b4c01e8bdd0f32316400980ad186e0a9448a83fb136e1af424d8003050622cc26388b102ee2c6445b84b900722b1c2f1807307b601dc35b84630a7e15142a18821002e0bd201cc06502320052010c8b5195230640008c2f145e))) (q (ReplayFast.packedGroup 3 0x1c45686b31166131c00f800d09f60ebc222848900360ce445a80610a65003600388ad012e000400188b7116210ac0bb82830c8622cc00783ad0216003400188b71056126c00388ad0b421acc4598867098e007c40c88991286002c4d880310b86012c14681df09c9003645a808700c20ce4006400f915a025c0008003116e0cf4458842b02ee0a0c3218867098e007c00881ff0366002c45a804306b6033c00740118b7622d440c85730fda1302006c99910e5002e0ff881906ba12b2003c8b7003a000400188b3003e0cf4012803710ce07fc44684c70366001c3c887bb08c2126c22787810efa13ec23286fb01e2) (q (ReplayFast.packedGroup 2 0x2242274001898a22c400188b7000e0a3c45a8001067a09e419d841d001622b402385a110321acc2c48639001209d442486250009002e19e8279067610540bb841101f2009449e83cb07a62772003c001000622dc458842b02ee0a0c3218007115a0cf400683d500aa0d9428f88b50016226a006c0010006) (ReplayFast.packedGroup 0 0x10602))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x808440400900000608000a000000004000000088024000810000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x808440400900000608000a000000004000000088024000810000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x808440400900000608000a000000004000000088024000810000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 59, 74, 77, 87, 91, 122, 157, 159, 175, 181, 182, 204, 207, 218, 226, 230, 235, 243] 0x808440400900000608000a000000004000000088024000810000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 37 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j14.mp hpred)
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
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j17.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 90 ≠ false
    have hv : Q7.OrbitH7.ext p d 90 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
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
    exact (j18.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
