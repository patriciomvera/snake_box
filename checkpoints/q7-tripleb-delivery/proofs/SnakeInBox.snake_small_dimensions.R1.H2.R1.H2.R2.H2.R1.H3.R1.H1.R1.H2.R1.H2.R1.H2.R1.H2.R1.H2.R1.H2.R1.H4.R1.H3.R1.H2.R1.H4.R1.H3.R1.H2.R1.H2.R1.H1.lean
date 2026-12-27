import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1c23746689d)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x12de54278))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x11f88e)) (leaf 0x14227448821))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x87)) (.fork (leaf 0x19226444809) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0xfb5ef3dc)) (leaf 0x1762cc4d83b)))) (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1de3ac5786f)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x145683286))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xe0dba24c)) (leaf 0x1de2fc5782f))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x2023fc4087f)) (leaf 0x1b22e44c889)) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x11161b268)) (leaf 0x1d63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1de3ac718cb)) (.fork (leaf 0xda1ac2682d) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0xd4da2246)) (leaf 0x1d62ec568ab))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0xda19416825)) (.fork (leaf 0x340580a012223846010) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x109151) (leaf 0x106605262)) (leaf 0x17e2bc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1fe3dc798d7)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xce12423843) (leaf 0xecdd2254)) (leaf 0x16a2cc52835))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xb5563234)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x11e635270)) (leaf 0x1ae34c63897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(prev h 21 4 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 13 7 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 76 [68, 92, 108] (by decide))⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(inc h 27 6 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(inc h 10 4 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(bitC h 39 0 4 (by decide)),(inc h 24 5 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 17 3 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(inc h 1 4 (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 31 4 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1d6394718a3)) (.fork (leaf 0x1d21e434867) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0xcd593242)) (leaf 0x16e2bc538a3))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x12222408809)) (.fork (leaf 0x19a2744680d) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x130830)) (leaf 0x1fa2f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1ea1d42a835) (leaf 0x1458da))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xe65c5388)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1ea3cc5a8b3)) (leaf 0x1b62ec4d893)) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x116e2626c)) (leaf 0x1e2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1e23b4758e5)) (.fork (leaf 0xde19c2782f) (leaf 0x13f677282))) (.fork (.fork (leaf 0x820f41d835) (leaf 0xdbdb024a)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xba15426845)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x10c611266)) (leaf 0x10f1c5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1fe3ec758db)) (.fork (leaf 0x1021fc3783f) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x12c8a8)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0x11d80a)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0xd619431843) (leaf 0x125e44274)) (leaf 0x1f63746d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(inc h 8 3 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 58 [42, 26, 122] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(prev h 15 4 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 77 [73, 93, 109] (by decide))⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 29 3 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(inc h 12 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 26 3 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 33 5 (by decide))⟩,(up h 109 [110, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1be36c4f85f)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x13e84c))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x120890)) (leaf 0x1ca2b4528a3))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x2402803004003004)) (.fork (leaf 0x19a2444688b) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xfe5f525e)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1f63cc69873)) (.fork (leaf 0xf21d432835) (leaf 0x148689288))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xe35bf37c)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x14227c4e89b)) (leaf 0x1762744d88b)) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x11462126a)) (leaf 0x1da3344684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c03803405004) (leaf 0x1f63ac5586b)) (.fork (leaf 0x10a16d) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x124898)) (leaf 0x1d62ec5588b))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1622bc1882f)) (.fork (leaf 0x16a2644a893) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x10960b414)) (leaf 0x1a632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x102a03) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xb212422809) (leaf 0x12b826)) (leaf 0x1ea2f45a835))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0xb956b236)) (leaf 0x17e27c4d897)) (.fork (.fork (leaf 0x1021842f821) (leaf 0x12263d272)) (leaf 0x1c23646b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(inc h 22 3 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(prev h 14 5 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 77 [78, 69, 93] (by decide))⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 28 5 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 2, 14, 22, 38, 70] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(bitC h 53 0 4 (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 25 4 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(inc h 2 5 (by decide))⟩,(up h 79 [77, 75, 95] (by decide))⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(inc h 32 5 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1d239462865)) (.fork (leaf 0x1d61ac2582b) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xd159b244)) (leaf 0x15e2b4558a3))) (.fork (.fork (.fork (leaf 0x109121) (leaf 0x7a0d40e815)) (.fork (leaf 0x14224447889) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1035ff3fc)) (leaf 0x1822fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1fa3d479875)) (.fork (leaf 0x1021e42c839) (leaf 0x14685c))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1298a2)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xb155b2b4)) (leaf 0x17a2844e895)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x11a62d26e)) (leaf 0x1e636c6b8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1e61dc39833) (leaf 0x14267d284))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x12689c)) (leaf 0x1de2c45782f))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0xea1cc2a853)) (.fork (leaf 0x1422644b889) (leaf 0x2b5))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x10e615428)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x18622c41803) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xf75e725a)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x11e88c)) (leaf 0x1822844f891)) (.fork (.fork (leaf 0xca18c22825) (leaf 0x129e4c276)) (leaf 0x1b632c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(inc h 9 4 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩⟩,⟨⟨⟨(bitC h 15 0 4 (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(prev h 23 6 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 122 [121, 126, 58] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(prev h 0 3 (by decide))⟩,(up h 78 [80, 74, 94] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 30 3 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(prev h 26 7 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 20 3 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 34 6 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1c237c6d89f)) (.fork (leaf 0xee19c23827) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0xc758730c)) (leaf 0x15629c51883))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x6a054)) (.fork (leaf 0x19623c45883) (leaf 0x14d86a))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xfc5f13e0)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1ea3cc71873)) (.fork (leaf 0xea1cc32855) (leaf 0x146685286))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xe25bd24e)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x17e2bc4f88f)) (leaf 0x17627c4e89b)) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x1358ba)) (leaf 0x1ba344668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1d638c6586b)) (.fork (leaf 0xfa1b43282d) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xd5da4246)) (leaf 0x1762bc5588b))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1a625449883) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x10760740c)) (leaf 0x18e31461883)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1f61ec3985b) (leaf 0x148860))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xeddd43a6)) (leaf 0x1722d452835))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x11b806)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x139842)) (leaf 0x3d86f0d81ae3484b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(prev h 6 5 (by decide))⟩,(up h 81 [83, 85, 65] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 21 6 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 14 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 77 [78, 79, 93] (by decide))⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 102 [101, 104, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(inc h 10 6 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(prev h 24 7 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 17 5 (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(pinD h 32 0 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1d61b43582b) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x820e41a829) (leaf 0xcf597242)) (leaf 0x1722a453889))) (.fork (.fork (.fork (leaf 0x240280300400420780e010) (leaf 0x7a0b40e80d)) (.fork (leaf 0x15e27c4888f) (leaf 0x150870))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1025fd3f8)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1f23d4798e5)) (.fork (leaf 0xee1cc33837) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1021041c821) (leaf 0xe75c738c)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ee3cc6b8d3)) (leaf 0x13a26c4681d)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x11862926c)) (leaf 0x1e234466891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1021c436831) (leaf 0x14167b284))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xdcdb224a)) (leaf 0x1de2fc588af))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0xa213c2684b)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x10d613424)) (leaf 0x1101c7)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1f63cc7587b)) (.fork (leaf 0x2022043e879) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xf55e3258)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0xc05792f0)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x13b8c6)) (leaf 0x1b634c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(inc h 8 7 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩,⟨⟨⟨(low h 16 [15, 14, 8, 32, 48, 80] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 23 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(prev h 15 6 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 78 [77, 70, 14] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 29 6 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(inc h 12 6 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 26 5 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 19 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(prev h 4 5 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x102a03) (leaf 0x202384688a1)) (.fork (leaf 0xd219c32849) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0xcb58f240)) (leaf 0x1ca2b4548a5))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x11620c05803)) (.fork (leaf 0x15a2744888d) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xff5f73ec)) (leaf 0x1822f45689d)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1e638c59873)) (.fork (leaf 0xfa1d42a835) (leaf 0x14968b288))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x128820)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1622bc568ab)) (leaf 0x1b627c4d893)) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x11562326a)) (leaf 0x3b0680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0xde1ac3384f) (leaf 0x13e675282))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xd95ab248)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0xf61cc1d833)) (.fork (leaf 0x13e2644b893) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x10a60d418)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1fa3ec758db)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x159eac292))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xf15db256)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xbc5712e0)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x13a8c4)) (leaf 0x1f23646b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 0 (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(inc h 7 6 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 22 5 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 77 [79, 73, 109] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 28 7 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 11 6 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(prev h 25 6 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 18 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(prev h 3 4 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1e23a472869)) (.fork (leaf 0xfa1b435865) (leaf 0x140850))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0xd2d9e33a)) (leaf 0x15e2b45582b))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1a224446889) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1318b2)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1111f5)) (.fork (leaf 0xfa1ec3583b) (leaf 0x15069928c))) (.fork (.fork (leaf 0xca15424845) (leaf 0xeadce252)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0xb355f2bc)) (leaf 0x17a2844e81d)) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x11c63126e)) (leaf 0x1e635c69853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x143856))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xdfdb824c)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xee1cc33863)) (.fork (leaf 0x1722644a889) (leaf 0x2bd))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x110619268)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x13224444809) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xf95eb25a)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0xc3d802fe)) (leaf 0x1c22844f821)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x12be50278)) (leaf 0x1fa3746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(prev h 9 7 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(bitC h 57 1 2 (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 16 6 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(prev h 0 7 (by decide))⟩,(up h 78 [80, 94, 14] (by decide))⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 30 7 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(inc h 13 5 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 27 4 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 20 7 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(prev h 5 5 (by decide))⟩,(up h 80 [79, 112, 16] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 35 3 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0xc6d8623e)) (leaf 0x16629451883))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x4f01e)) (.fork (leaf 0x11e23445883) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xfbdf03de)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x145e84286))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x12781e)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ba3344e88d)) (leaf 0x13e2744d893)) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x111e1c268)) (leaf 0x1d636c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1f63bc7586b)) (.fork (leaf 0xe21b43282d) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0xd55a3246)) (leaf 0x1762bc558a3))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0xea1941a825)) (.fork (leaf 0x13625449883) (leaf 0x153876))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x106e0640a)) (leaf 0x2023045e8b1)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0xf61cc3583b) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xed5d33a4)) (leaf 0x1722d452895))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xb6565234)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x11f637270)) (leaf 0x3d86f0d81ae3184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(inc h 6 4 (by decide))⟩,(up h 81 [82, 89, 65] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(prev h 21 5 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 77 [78, 79, 73] (by decide))⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 27 7 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(inc h 10 5 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 24 6 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 17 4 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(inc h 1 6 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 31 6 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1e6394718a3)) (.fork (leaf 0x1d21a433829) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0xce595242)) (leaf 0x15229c52889))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x15222414809)) (.fork (leaf 0x13e2444788b) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x101dfc260)) (leaf 0x3783f0600bd1742d04e03c)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0xf21dc33837) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xe6dc638a)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1ee3cc5b8b3)) (leaf 0x17a2744d895)) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x11762744c)) (leaf 0x1c234466891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x108a0f) (leaf 0x1428d4))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0xdc5b124a)) (leaf 0x1de2c4578a7))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0xea1942a845)) (.fork (leaf 0x1ae27c4b893) (leaf 0x15787e))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x10ce12422)) (leaf 0x1ae32463847)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1f63cc758db)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xf45e1258)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0xbf57723a)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0xe619431823) (leaf 0x126e46274)) (leaf 0x1f637c6d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(inc h 8 5 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 23 3 (by decide))⟩,(low h 94 [93, 96, 90, 78, 126, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(prev h 15 5 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 78 [77, 74, 94] (by decide))⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 29 4 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(inc h 12 5 (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 26 4 (by decide))⟩,(up h 99 [100, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 19 4 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(inc h 4 3 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 33 7 (by decide))⟩,(up h 109 [111, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1be35c4f85f)) (.fork (leaf 0xe21a433865) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0xca58d240)) (leaf 0x1ca2d4528a3))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x19a2744688b) (leaf 0x14e86c))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xfedf63ea)) (leaf 0x1822f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1e638c698b3)) (.fork (leaf 0xfa1d432855) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xe45c124e)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1da394568a5)) (leaf 0x1b62ec4e89b)) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x114e2226a)) (leaf 0x3b06e0cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0xe21bc3584f) (leaf 0x13de74282))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xd85a9248)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x7a0ec1a833)) (.fork (leaf 0x16a25449815) (leaf 0x15587a))) (.fork (.fork (leaf 0xb215429845) (leaf 0x109e0c416)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1021f43d86d) (leaf 0x149862))) (.fork (.fork (leaf 0xb214424809) (leaf 0xf05d9256)) (leaf 0x1722dc59837))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xba56d236)) (leaf 0x1be27c4d81f)) (.fork (.fork (leaf 0x10218428821) (leaf 0x12363f272)) (leaf 0x1f23646b8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(inc h 7 4 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(prev h 22 4 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(inc h 14 7 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 28 6 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 11 4 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(prev h 25 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 18 3 (by decide))⟩,(up h 91 [92, 89, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(inc h 2 7 (by decide))⟩,(up h 79 [77, 111, 15] (by decide))⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(inc h 32 7 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ea39452865)) (.fork (leaf 0xe21b435865) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xd1d9c336)) (leaf 0x15e2b45588b))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x13a2540e815)) (.fork (leaf 0x1a224447889) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xc214427811) (leaf 0x103e003fe)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1ea3cc5a875)) (.fork (leaf 0xfa1ec3985b) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xca15422843) (leaf 0xe9dcc252)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xb255d2b8)) (leaf 0x17a2844e88d)) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x11b62f26e)) (leaf 0x1e635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1e61cc31833) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xdf5b724c)) (leaf 0x1de2fc578ab))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x20238440861)) (.fork (leaf 0x1b22644b889) (leaf 0x2b9))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1348b8)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x2023f47a8bd)) (.fork (leaf 0x18624c41803) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xf85e925a)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xc357f23c)) (leaf 0x14227c48821)) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x13c848)) (leaf 0x3e86f0dc1b63486509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(prev h 9 5 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 23 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 16 4 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(prev h 0 5 (by decide))⟩,(up h 78 [80, 70, 94] (by decide))⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 30 5 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(inc h 13 4 (by decide))⟩,(up h 87 [85, 95, 119] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 20 5 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 5 4 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(pinD h 35 0 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0xc8589310)) (leaf 0x15a2a4528a3))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x2102202402803004)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xfcdf23e2)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1ee3cc718b3)) (.fork (leaf 0xea1cc2a835) (leaf 0x144858))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xe2dbe37a)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1be35c4f897)) (leaf 0x1762744d893)) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x113e2026a)) (leaf 0x1ba3346584d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1f63ac658ab)) (.fork (leaf 0x2d83b03e0700da1a82602c) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xd65a5348)) (leaf 0x1d62bc5588b))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0xf61ac1d82b)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x154878))) (.fork (.fork (leaf 0xe615429813) (leaf 0x108e0a264)) (leaf 0x1c631461883)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1f61ec3583b) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xb212423809) (leaf 0xee5d53a8)) (leaf 0x1ea2e45a835))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0xb8569236)) (leaf 0x17e2844f897)) (.fork (.fork (leaf 0x10415f) (leaf 0x12163b272)) (leaf 0x3d86f0d81ae34863056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(prev h 6 7 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(prev h 21 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(prev h 14 4 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 77 [78, 73, 93] (by decide))⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(inc h 28 4 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(low h 54 [53, 56, 62, 38, 22, 118] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(prev h 10 7 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 25 3 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(prev h 17 6 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(inc h 2 3 (by decide))⟩,(up h 79 [80, 75, 95] (by decide))⟩,⟨⟨(bitC h 46 0 1 (by decide)),(inc h 32 3 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1da39471865)) (.fork (leaf 0x1d61ac3182b) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x122894)) (leaf 0x1722a452889))) (.fork (.fork (.fork (leaf 0x102121) (leaf 0x13a2340e80d)) (.fork (leaf 0x15e27c4780f) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x102dfe3fa)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c05c09006) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1ee1dc33837) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xe7dc838e)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1f63cc758e3)) (leaf 0x17a2744d81d)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x13783e)) (leaf 0x1a233448851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1e61ec3a873) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xdd5b324a)) (leaf 0x1de2c45788f))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xbe16c2784b)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x10de14426)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x12622c41803) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x12d82a)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xc157b2f4)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x128e4a276)) (leaf 0x1b634c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩⟩,⟨⟨⟨(bitC h 15 0 0 (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 23 5 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [9, 15, 3, 27, 43, 75] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(prev h 15 7 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 78 [77, 94, 14] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 12 7 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 26 6 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(prev h 4 7 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 34 4 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x106a0b) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1d21a433865) (leaf 0x13466127c))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x121812)) (leaf 0x1ca2d4568a5))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x14620c11803)) (.fork (leaf 0x19a2b44888d) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xffdf83ee)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1ea1d432855) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x10613f) (leaf 0xe5dc4250)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1de3ac578ab)) (leaf 0x1b627c4d88b)) (.fork (.fork (leaf 0xc21742d855) (leaf 0x13683c)) (leaf 0x3b06e0d019a3286204c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0xde1ac2782f) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x12581a)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x820fc1e83b)) (.fork (leaf 0x1ae2644b893) (leaf 0x15687c))) (.fork (.fork (leaf 0xb215422815) (leaf 0x10ae0e41a)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1021fc3b85f) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xf25dd256)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xbd5732e4)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0xce19431823) (leaf 0x125643274)) (leaf 0x1b235c4c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 2 (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 22 6 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(inc h 15 3 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 77 [79, 69, 109] (by decide))⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 29 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(pinD h 12 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [29, 30, 31, 32] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(prev h 25 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 18 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(prev h 3 6 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 33 4 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1de3b4758e3)) (.fork (leaf 0xda1ac3282d) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x123896)) (leaf 0x1d62b4558a3))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1422741081d)) (.fork (leaf 0x1a228448889) (leaf 0x152874))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x105e04262)) (leaf 0x17e2dc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1f23dc798b7)) (.fork (leaf 0xfe1ec3985b) (leaf 0x14785e))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x12a824)) (leaf 0x1e62cc49833))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xb4561234)) (leaf 0x1ba2744a81d)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x1388c0)) (leaf 0x1e636c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1e23bc758af)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x144e82286))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xe05b924c)) (leaf 0x15e29c4782f))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x2023e440879)) (.fork (leaf 0x1722844c889) (leaf 0x63e))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0x110e1a268)) (leaf 0x1d636c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x85)) (.fork (leaf 0x19224444809) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xfadee25c)) (leaf 0x17a2ec5983b))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0xc4d82302)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x12ce52278)) (leaf 0x1ba36c6685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 24 4 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 89 [73, 121, 25] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(inc h 1 2 (by decide))⟩,(up h 78 [74, 110, 14] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 13 6 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(finish h)⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(inc h 27 5 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(inc h 21 3 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(prev h 5 7 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 35 5 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1fa3746689d)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x13d84a))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0xc658523e)) (leaf 0x14e29451883))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x4e01c)) (.fork (leaf 0x1922a444809) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xfbdf025c)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x145683504))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xe0dba372)) (leaf 0x1de2bc4782f))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x17a2b44e88d)) (leaf 0x3605c0a01322584a018)) (.fork (.fork (leaf 0xf61742d84b) (leaf 0x11161b434)) (leaf 0x1d63346584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1de3ac7186b)) (.fork (leaf 0xe21b43284d) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0xd4da2342)) (leaf 0x1d62b45588b))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x15a29416825)) (.fork (leaf 0x12e25449883) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xb615429843) (leaf 0x106e06262)) (leaf 0x2023045e8b9)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1fe3dc798b7)) (.fork (leaf 0xf61cc3585b) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xed5d3254)) (leaf 0x1ea2f45c8b5))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xb5d64234)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x11ee36270)) (leaf 0x3d86f0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(inc h 6 3 (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(inc h 21 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(prev h 13 7 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,(low h 76 [75, 74, 80, 92, 108, 12] (by decide))⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(prev h 27 6 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(prev h 10 4 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 24 6 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 17 4 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(inc h 1 5 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(inc h 31 5 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1e6394718c3)) (.fork (leaf 0x1d21a433849) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0xcdd94242)) (leaf 0x16e2bc53827))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1322240c809)) (.fork (leaf 0x19a2b44680d) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1308b0)) (leaf 0x17a2b44e83d)))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0xf21dc39867) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xe6dc6250)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x17e2ec5b8b3)) (leaf 0x1b62ec4d88b)) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x11762726c)) (leaf 0x1a233464851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1de1bc3384f) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0xdbdb035e)) (leaf 0x1622bc5388f))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xda19426845)) (.fork (leaf 0x16e27c4b893) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x10ce12266)) (leaf 0x1ae324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1021fc2f83f) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xb613425843) (leaf 0xf3de0258)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x11d88a)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0xd619431823) (leaf 0x126645274)) (leaf 0x1ba36c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(inc h 8 4 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(inc h 15 5 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 77 [69, 93, 109] (by decide))⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 29 4 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(prev h 12 4 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 26 4 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 19 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 33 6 (by decide))⟩,(up h 109 [110, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0xc9d8c240)) (leaf 0x15a29451825))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x640a813024043084)) (.fork (leaf 0x15a2744688b) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xfedf625e)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1f63cc59873)) (.fork (leaf 0xf21d42a835) (leaf 0x148689510))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xe3dc037e)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x17a2d4568a5)) (leaf 0x1b62744d88b)) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x114621440)) (leaf 0x3b06e0d019a3104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0xe21bc35867) (leaf 0x13d673282))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xd7da8248)) (leaf 0x17a2c4568a5))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x720dc1a833)) (.fork (leaf 0x16a2744a893) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x109e0c264)) (leaf 0x1c634c61883)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x104a07) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xd212422809) (leaf 0x12b8a6)) (leaf 0x1ea2d452835))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0xb9d6c236)) (leaf 0x17e27c4d81f)) (.fork (.fork (leaf 0x1021842c821) (leaf 0x122e3e272)) (leaf 0x1c23646b859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(inc h 7 3 (by decide))⟩,(up h 82 [81, 86, 18] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(inc h 22 4 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(prev h 14 6 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 77 [78, 69, 109] (by decide))⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 28 5 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 11 3 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 25 5 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(inc h 2 6 (by decide))⟩,(up h 79 [77, 95, 15] (by decide))⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 32 6 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1ea39462865)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0xd1d9c244)) (leaf 0x1762bc568ab))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0xba1540e815)) (.fork (leaf 0x16224447889) (leaf 0x151872))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x103e00260)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1468dc))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xe95cb252)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0xb1d5c2b6)) (leaf 0x1ba2844e895)) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x11ae2e26e)) (leaf 0x1b635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1e61ec39853) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0xdedb624c)) (leaf 0x15e2ac5388f))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xf61cc2d853)) (.fork (leaf 0x1722644b889) (leaf 0x2b7))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x134838)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x110a1f)) (.fork (leaf 0x14624c41803) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0xf7de825a)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xc2d7e23c)) (leaf 0x1c22844f891)) (.fork (.fork (leaf 0xea1b434865) (leaf 0x12a64d276)) (leaf 0x1f636c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(inc h 9 5 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 23 7 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 16 3 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(prev h 0 4 (by decide))⟩,(up h 78 [80, 74, 110] (by decide))⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 30 4 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(inc h 13 3 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(inc h 20 4 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(inc h 5 3 (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 34 7 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1c237c6b89f)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x13065927a))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0xc7d8830e)) (leaf 0x388590aa14c29051822))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x79072)) (.fork (leaf 0x19626c45883) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xa213c25847) (leaf 0xfcdf225c)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1f63dc79873)) (.fork (leaf 0xea1cc32835) (leaf 0x146685508))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xe2dbe24e)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x17a2d44e895)) (leaf 0x1b627c4e89b)) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x11361f26a)) (leaf 0x1ba334658c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1d638c5586b)) (.fork (leaf 0xda1942682d) (leaf 0x13be70280))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0xd5da4346)) (leaf 0x1d62ec578ab))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1a626c49883) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1328b4)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x112a23)) (.fork (leaf 0xf61ac2d83b) (leaf 0x1488e0))) (.fork (.fork (leaf 0xa212423809) (leaf 0xee5d5254)) (leaf 0x1ea2e45a895))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0xb7d68236)) (leaf 0x14227c4b88f)) (.fork (.fork (leaf 0x10115f) (leaf 0x1398c2)) (leaf 0x3786c0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(prev h 6 6 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(inc h 21 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 14 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(up h 77 [78, 79, 109] (by decide))⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(inc h 28 3 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(prev h 10 6 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 17 6 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(inc h 2 2 (by decide))⟩,(up h 79 [80, 75, 71] (by decide))⟩,⟨⟨(bitC h 46 0 0 (by decide)),(pinD h 32 1 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1e63ac71863)) (.fork (leaf 0x1d61bc3584b) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x122814)) (leaf 0x1622a452889))) (.fork (.fork (.fork (leaf 0x240280300400420780e018) (leaf 0xba1340e80d)) (.fork (leaf 0x15e27c4788b) (leaf 0x1508f0))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x102dfe260)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1f23d4798b5)) (.fork (leaf 0xfe1dc33837) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x10210418821) (leaf 0xe7dc8250)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ea3cc728e3)) (leaf 0x1ba2f44e89b)) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x118e2a26c)) (leaf 0x1e234466851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0xdcdb2362)) (leaf 0x17e2c45782f))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xba16c2684b)) (.fork (leaf 0x1ae27c4b817) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x10de14266)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x2022043c861) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xf5de4258)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xc0d7a2f2)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x128649276)) (leaf 0x1f636c6985b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩,⟨⟨⟨(low h 16 [15, 14, 12, 32, 48, 80] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 23 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(inc h 15 7 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 78 [77, 94, 110] (by decide))⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 29 7 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(prev h 12 6 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 26 6 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 19 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(prev h 4 6 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 34 3 (by decide))⟩,(up h 109 [105, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xd219c32829) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xcbd9031e)) (leaf 0x15a2a452825))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x12620c09803)) (.fork (leaf 0x19a2744888d) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xffdf825e)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0xea1942a835) (leaf 0x14968b514))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1288a0)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x17a2ec568ab)) (leaf 0x17627c4d88b)) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x115623444)) (leaf 0x370680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0xde1ac3382f) (leaf 0x13e6754e8))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xd9dac248)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1722dc1c837)) (.fork (leaf 0x16e2644b893) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xea15429815) (leaf 0x10ae0e264)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1021fc3d85f) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xf1ddc256)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xbcd722e2)) (leaf 0x3785f0a013e2584701e)) (.fork (.fork (leaf 0xce19431843) (leaf 0x124e42274)) (leaf 0x1f23646b859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(prev h 7 7 (by decide))⟩,(up h 82 [84, 86, 18] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 22 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 77 [79, 69, 93] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 28 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 40 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 11 7 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(inc h 25 7 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 18 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(prev h 3 5 (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 33 3 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1f23a472869)) (.fork (leaf 0xda1ac3284d) (leaf 0x1408d0))) (.fork (.fork (leaf 0x102139) (leaf 0x123816)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x13e25c0f817)) (.fork (leaf 0x16228448889) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x105603262)) (leaf 0x1fe2fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1f23dc798d7)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xca15426845) (leaf 0xeb5cf252)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x11a804)) (leaf 0x17a2744a81d)) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x138840)) (leaf 0x1e636c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1da3345686d)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x144681286))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xdfdb836e)) (leaf 0x1de2bc5388f))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x2023c440871)) (.fork (leaf 0x1b22644a889) (leaf 0x2bf))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x110619430)) (leaf 0x1d6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x5)) (.fork (leaf 0x15224444809) (leaf 0x14c868))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x12e82c)) (leaf 0x17e2f45d83b))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0xc4581300)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x12c651278)) (leaf 0x1ba36c6689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(pinD h 10 0 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 24 3 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 16 7 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 78 [74, 94, 14] (by decide))⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(prev h 13 5 (by decide))⟩,(up h 87 [83, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(prev h 27 4 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(prev h 5 6 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 35 4 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xce18c23827) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0xc758723e)) (leaf 0x1c629451883))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x6704e)) (.fork (leaf 0x13623445883) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xfc5f125c)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1f63d479873)) (.fork (leaf 0xfa1d439865) (leaf 0x145e84506))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x12789e)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1da3345688d)) (leaf 0x13e2744d88b)) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x111e1c436)) (leaf 0x1d636c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1de3ac6586b)) (.fork (leaf 0xfa1b43284d) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0xd55a3344)) (leaf 0x1d62bc558a3))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0xee19c1b827)) (.fork (leaf 0x16625449883) (leaf 0x1538f6))) (.fork (.fork (leaf 0xb615429813) (leaf 0x107607262)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0xf61cc2d83b) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0xeddd4254)) (leaf 0x1ea2e45a8a5))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0xb6d66234)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x11fe38270)) (leaf 0x3d86c0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(inc h 6 5 (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(inc h 21 6 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 77 [78, 79, 69] (by decide))⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(prev h 27 7 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(prev h 10 5 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 24 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(inc h 17 5 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(inc h 1 7 (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(inc h 31 7 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1d61b43584b) (leaf 0x13666527e))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0xced96242)) (leaf 0x1622a453889))) (.fork (.fork (.fork (leaf 0x240280300400420700c010) (leaf 0x19222424809)) (.fork (leaf 0x15e2444788b) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1025fd260)) (leaf 0x1121bd)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0xfe1dc39867) (leaf 0x14c691520))) (.fork (.fork (leaf 0x1021041e821) (leaf 0xe75c7250)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1da3ac668cb)) (leaf 0x1ba2744d895)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x117e2826c)) (leaf 0x1c234466851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1021c436851) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xdc5b1360)) (leaf 0x1622bc5382f))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xde19c27847)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1578fe))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x10d613266)) (leaf 0x38c398670c818e30843046)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1f63cc758bb)) (.fork (leaf 0x2022043f879) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xf4de2258)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0xbfd782ee)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x13b846)) (leaf 0x1be36c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(inc h 8 6 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩,⟨⟨⟨(low h 16 [14, 12, 8, 32, 48, 80] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 23 4 (by decide))⟩,(bitC h 29 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(inc h 15 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 78 [77, 74, 110] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 29 5 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(prev h 12 5 (by decide))⟩,(up h 87 [88, 83, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 26 5 (by decide))⟩,(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 19 5 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(prev h 4 4 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 109 [111, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x2023846c8d1)) (.fork (leaf 0xf21a433865) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0xcad8e240)) (leaf 0x16a2b4548a5))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x19a2b44688b) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xff5f725e)) (leaf 0x1822f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1e638c69873)) (.fork (leaf 0xfa1d432835) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xe45c1380)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x17e2dc578a7)) (leaf 0x17627c4d893)) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x114e22442)) (leaf 0x3b06e0d019a3284604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0xe21bc3384f) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xd8daa248)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x7e0ec1b833)) (.fork (leaf 0x16a2744c895) (leaf 0x1558fa))) (.fork (.fork (leaf 0xb215429815) (leaf 0x10a60d264)) (leaf 0x19a324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1021f43685d) (leaf 0x1498e2))) (.fork (.fork (leaf 0xd216424809) (leaf 0xf0dda256)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xbbd702de)) (leaf 0x1be27c4b81f)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x13a844)) (leaf 0x1b235c64859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(inc h 7 5 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 22 5 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(prev h 14 7 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 77 [79, 73, 93] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 28 6 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 11 5 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(inc h 25 6 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 18 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(prev h 3 3 (by decide))⟩,(up h 79 [75, 111, 15] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1ca31452865)) (.fork (leaf 0xe21b43582d) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0xd259d338)) (leaf 0x1d62bc568ab))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0xea1541a815)) (.fork (leaf 0x14224446889) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x131832)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x3e83f07c0f51c83505a074)) (.fork (leaf 0xfa1ec3585b) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xca13424845) (leaf 0xea5cd252)) (leaf 0x1e62dc59833))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xb2d5e2ba)) (leaf 0x1ba2f45089d)) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x11be3026e)) (leaf 0x1e635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1da394668ad)) (.fork (leaf 0x1e61cc29833) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xdf5b736c)) (leaf 0x1de2bc5588f))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xd219c32863)) (.fork (leaf 0x1422644a889) (leaf 0x2bb))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x10fe18268)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x18628c41803) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xf8dea25a)) (leaf 0x1f22e45b839))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xc357f2fc)) (leaf 0x1822844f821)) (.fork (.fork (leaf 0xda19422825) (leaf 0x13c8c8)) (leaf 0x1c23746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(prev h 9 6 (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(low h 122 [124, 126, 114, 106, 90, 58] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 16 5 (by decide))⟩,(up h 89 [91, 121, 25] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(prev h 0 6 (by decide))⟩,(up h 78 [80, 94, 110] (by decide))⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 30 6 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(prev h 13 4 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 27 3 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 20 6 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(prev h 5 4 (by decide))⟩,(up h 80 [79, 96, 16] (by decide))⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1be36c6b89f)) (.fork (leaf 0x398370680ce18823026) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x120810)) (leaf 0x16a2b4528a3))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x610a212422843084)) (.fork (leaf 0x15a2444688b) (leaf 0x168eca592))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x12f82e)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1f63cc698b3)) (.fork (leaf 0xf21d432855) (leaf 0x1448d8))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xe35bf24e)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1ee35c5b897)) (leaf 0x1b62744d893)) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x113e2043e)) (leaf 0x19a32c4684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c03804006804) (leaf 0x1f63ac6586b)) (.fork (leaf 0x10716d) (leaf 0x141852))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x124818)) (leaf 0x1d62bc5582b))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1622b41882d)) (.fork (leaf 0x13a2644a893) (leaf 0x1548f8))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x10960b264)) (leaf 0x19631c61883)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xa212422809) (leaf 0xeedd63aa)) (leaf 0x1ea2f45a895))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xb8d6a236)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0x10aa13) (leaf 0x121e3c272)) (leaf 0x1c23646b8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 14 5 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 77 [78, 73, 109] (by decide))⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 28 4 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [8, 2, 14, 22, 38, 70] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(bitC h 53 0 3 (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 25 4 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 17 7 (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(inc h 2 4 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(inc h 32 4 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1ca38c62865)) (.fork (leaf 0x1d61ec3582b) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0xd0d9a244)) (leaf 0x1722c454889))) (.fork (.fork (.fork (leaf 0x104121) (leaf 0xbe13c0f80f)) (.fork (leaf 0x12223c46889) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1035ff260)) (leaf 0x1822fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1021e43b839) (leaf 0x14d693524))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x129822)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xb0d5a2b2)) (leaf 0x1ba2744d81d)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x1378be)) (leaf 0x1b635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1e61dc39853) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x12681c)) (leaf 0x1622bc4782f))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xba16c2a853)) (.fork (leaf 0x13225c4a889) (leaf 0x2b3))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x10e615266)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x14622c41803) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x12d8aa)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x11e80c)) (leaf 0x14227c4c821)) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x12964b276)) (leaf 0x1f636c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(inc h 9 3 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩,⟨⟨⟨(bitC h 15 0 1 (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 23 6 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(prev h 0 2 (by decide))⟩,(up h 78 [77, 110, 14] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 26 7 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(inc h 34 5 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108a0f) (leaf 0x1d6394718c3)) (.fork (leaf 0x1d21c434867) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x121892)) (leaf 0x16e2bc548a7))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x18620c21803)) (.fork (leaf 0x19a2b44e88d) (leaf 0x14f86e))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1005f93f0)) (leaf 0x1fa2f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1ea1d432835) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x10a13f) (leaf 0xe65c5250)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1722dc5a8b3)) (leaf 0x1b62ec4f89b)) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1368bc)) (leaf 0x1c2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0xfe1bc3384f) (leaf 0x13ee764ea))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xdb5af24a)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x20230440841)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1568fc))) (.fork (.fork (leaf 0xba15422815) (leaf 0x133836)) (leaf 0x3883906a0c818a30842044)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1021fc3b83f) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x12c828)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0xbdd742e6)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x125643484)) (leaf 0x1be3746d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 3 (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 22 7 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(inc h 15 4 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 77 [79, 93, 109] (by decide))⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 40 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 12 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(pinD h 26 0 (by decide))⟩,(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(prev h 3 7 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 33 4 (by decide))⟩,(up h 109 [110, 111, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1da3ac7186b)) (.fork (leaf 0xfa1b43582d) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0xd45a1246)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x14227c1081f)) (.fork (leaf 0x1a22c448889) (leaf 0x1528f4))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0x105e04406)) (leaf 0x1fe2fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0xfe1ec3583b) (leaf 0x1478de))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x12a8a4)) (leaf 0x17a2d459835))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xb4d62234)) (leaf 0x1ba2f44e81d)) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x11de34270)) (leaf 0x1b235c69897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1fe3bc758af)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x144e82502))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xe05b9370)) (leaf 0x1de2bc5382f))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x2023f44087d)) (leaf 0x1b22844c889)) (.fork (.fork (leaf 0x102159) (leaf 0x110e1a432)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x7)) (.fork (leaf 0x15226444809) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xfb5ef25c)) (leaf 0x17a2ec4d83b))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x11f80e)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x12d653278)) (leaf 0x1fa3746d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(inc h 10 3 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(prev h 24 4 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(inc h 1 3 (by decide))⟩,(up h 78 [94, 110, 14] (by decide))⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(inc h 31 3 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(prev h 13 6 (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 76 [80, 68, 108] (by decide))⟩,⟨⟨(bitC h 43 0 0 (by decide)),(prev h 27 5 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(inc h 21 4 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 35 6 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3aaa7a7cf491e9b0d1c1a18ea69e97024c06d4f4985ca3c0a7a3c34d06963a9a7a2c32506563aaa7a1cd6d1af93bde77b8bd49e833bdc5e94f3f9dee2f4279ecef7179d3cee77b8bcc9dd33ba45754f399dd22ba279bcee915cd3cd67748ae49e673ba45714ecf9d9e2b72798cecf15b53cbe7678ad89e5b3b3c56b4f2b9d9e2b52769ced315753ca67698ab89e4f3b4c55b4f259da62ad2791ced315653c867758aaa9db33b6452c4f1f9db2295a78eced914a93c6e76c8a529e333b9c5254ee59dca28d278bcee514653b7e76f8a229e2b3b7c5104ee19dc2285276acee114253b465028ed11daa27da789ced113e53c4648087669e1f23f43af4f0d91fe0562785c8ff01613c2647d80a09e0f23ec0294f0591f6013a781c3a107213c062cf88eb0e053bfe481804d01b53bf634686170cb93bee2f885f3122d3be607e89049def2f2475a8bca9deb1b9437386e90dd63ab4779c7a50f52245a778c90501f6368407f4eef8126022a765c82710523aa2766c65d1306196a76dca2b145a3b5e04f89089da72abc7598ab09d9f2b443118ad29dbb2af44a18abe9dc72bb431c8aee9dd32b7c75d8ae09ddb2a6c54c8a6f127a29c2775ca5d1dd63b9c76c8a951dda292452c8a691dd63b647728a951dda2a5c53e8a7f14de29c45328a571dd22912776ca87150a28ec49d8a3c9dd73bac7768ed914b63b9c5268ee314723b7c5148edd1d9e3b4c76b8edb1d9a3b2c6bd8d7913713b2e76589c69d9b3b344ea4edb9db6277a76bced713d93b4e76989fc9d9f3b3c5064edd9dba286a776ca5d14d93bae76c8ee71dca2a045418a6f14e229745348a5914963ba65198a2b126a28b2768ced113c23abc4f14ed19da2279276cca4f1d722942773cee51dc628da772cee51dce3b6476a8ed1140e282450089f513ee27c44f28e3513c53b9e7708a169dcb3b7c5124ee39dc63b8476e8a189dc73b7c5134ee1941e3adc5084edf943a3ac450f4edd9d9e3b645054ecf9da63b3c4fd4ed39dae3b4c4f54ed79db63b5c4ee4edb9db63b746bc8d77136d3b7676589c49db73b344e94ed99d9e3b544fc4ecf9da63b3c4f44ed39dae3b4c4ed4ed79dae3b646bb8d7513693b6676589c29daf3b344e84ed59d9e3b444f34ecf9da63b3c4ec4ed39da63b546ba8d7313653b5676589c09da73b344e74ed19d9e275c7688ed31ae235bc4d74ed39d9626f2768cecd13953b3e7678ed11ae635c44d84ed19d9626fa767c9cd1d9b23fc4e44ecb91f626ea764c0091302002a763c00912fe002a762c00912fa002a761c00912f6002a760c00912ea002a75fc00912be002a75ec005124e001a75dc005124a001a75cc0051246001a75bc0051242001a75ac001123e000a759c001123a000a758c0011236000a757c0011232000a756c90111fa244a755c8ff11f62442754c8fd1202243a753c8fb11fe2432752c8f500153a8e467800a9d4323340054e9f9032002a74ec81700153a6e3ba80069d331dcc0034e978ee2001a74ac76f000d3a4e3b680069d231dac0034e8f8ea6000a746c75100053a2e3a780029d131d340014e878e96000a742c74900053a0e3a2800a9d031d0c0054e7f8c5e001a73ec62d000d39ee31580069cf318a40034e778c4e001a73ac625000d39ce30480029ce3181c0014e6f8c0a000a736c603000539ae2c080069cd315fc0034e678afa001a732c57b000d398e2bc80069cc315dc0034e5f8aea001a72ec573000d396e2b880069cb315bc0034e578a96000a72ac5490005394e2a380029ca315140014e4f8a86000a726c53f000d392e29e80069c9314ec0034e478a72001a722c537000d390e29a80069c8314cc0034e3f8a62001a71ec52f000d38ee28580029c7314240014e378a0e000a71ac505000538ce0038503000938c60038501000938be00384ff000938b600384fd000938ae00384fb000938a600384f90009389e00184f70001389600184f50001388e00184f30001388600184f10001387e00184ef0001387600184ed0001386e00484eb0015386600484e90015385e00484e70015385627180089c2713840044e1189be0022707c4dd0011383626d80089c17135c0044e0989aa0022703c4b10011381625780089c0711a40044e0188ce00226ffc3d5001137f61e980089bf70f440044df985ae00126fbc2d5000937d616980049be70b440024df1859e00126f7c2cd000937b616580049bd70b240024de9855600226f3c2a90011379615380089bc70a940044de1854600226efc2a1001137760b480049bb7059c0024dd982ca00126ebc163000937560b080049ba7057c0024dd182ba00126e7c1370001373609a80009b9704cc0004dc9819e00126e3c0cd0009371606580049b8703240024dc1818e00126dfc0c5000936f606180049b7703040024db9817e00126dbc0bd000936d604480009b67021c0004db1810a00026d7c081000936b603f80049b5701f40024da980f600126d3c0790009369603b80049b4701d40024da180e600126cfc0710009367601980009b3700c40004d99805e00026cbc02d00013656002802b000d364e0028029000d36460028027000d363e0028025000d36360028023000d362e0028021000d362600080170005361e00080150005361600080130005360e000801100053606000800f000535fe000800d0005) (ReplayFast.packedGroup 6 0x7d27f0c039006e240c474863710de00f46cc8fe11fca216c7f386590e463e9412e81cf0e723dbc33d8fcca027401401b803d1b32366c804890b200a15ac40a8039006e240c01e8d991b363adc75790130e823f147ee8eb7007a00e401b8903200a15ac07a88151b3636648098e150e8220044018fdb20161ee47ec4fdd9fba3eaa80ac90708b20c72804d00912053f763918255039e08247b786210c3e23147ee86dc9fb321bc31b86591fce3f62809c8150ad63f1412b895504a53f1648187110b123f143198f771ea6200440187b90bd217947e9886f0cb140462c2854ca01f1864756500d920e117418e4f8f96f23e3a805c8050ff60e427bbc9031eee3f144028390a0133e6c7e28fb31f553e667cc8e9b0f25401e246847ea00b24141de89069f23242c2548f90a0073fd448a50019a8a12b46a34fff86ce25941b44f8f9fd62e645ca8bab17522ee45db8bc7178a3bdc7a08be517c62fcc5f88c0117fe303c5c88c0d18422e9c60e8b8d186a2ed46188ba318962f0c6238bb31e7e318c5e08be118ea3cf45f78c8917ba2ff464e8bed181632b45fd8c19197630246168cc7182a310c6698c2918be337c61f8c7119d6316c6428cf718da32646828c811952344464a8cb91a3a32946628d27196e33446988cc319ba333c6738cdb19e6338c6808cf11a1a33fc68d8d0b1a4a34646978d231a7634b46a18d371f1d3e667328f989ffb088c48a4ffb90b226b442b4ff98d1e1a4c48b4ff59d863fd27fbccfb083a33f27fac435082a114c2354f099a7a127469f4fc38fb2245a7f5cd4d1d8a353a7f9c7790f761d5c3aa4fa99f52240a7d3cfa71fe63e9c7f58eaf006e00f401c89031dae3f0c482823d048a38342b58eb71b1635fc265886f11d2241c1df8f0b016602dc00c801d01460a7478489370e8218dc7e68fed1f561c6c7ea8fe70d06196c0a58ff103e53fce263890a9fe337847f7c1fb05353f5601c8037120600f47d587210e3218dc3a0886f1b523adc6cd8d971d5e35fc42d88291d963ee42c28fd50a9a171c44685e50bd63a547e98ead0cb639d43444fed9f9a18dc437880110063f6c32c866d10b63f647f4c7b71d953f367e689049fc739d473b86549fd73e9c7f580391d5e366401b803d12063b5c7e189051f4e3f8c265863711d221bc483856b098e0efc7f2885b1fce19643918fa504ba1ce40e788c51ede3fa444d4feb898e242a7f4c6211f713f9e482866d0cd23f327f2c0390c6e21bc01b8903007a3adc6cc8eaf1afe20a47658fb90b0a153435e825d0e463eac7a986591002200c2f485e51fa53f8e7d38fc3120a15ac76b8907077e3f84263890a9fc300dc48180390e2200f42c48f530bca17a47e2880310023adc75788ed0c661cdc38186b91f723f4c43786589fbf1aec35c8ea89f4f3f0c482856b006e240c76b803d1d6e36647d38fdf0ff63ddc2c588111f56171c3918fb30bca095448581c1039e1cf47e74fdf9f4e241c7e189050ad600dc4818ed7007a3adc6cc8eaf077e3f7c01b89031dae362c6bf8fc3120a15ac4838f0b016600640518f09077e3e9c70a8039007a3adc6cd8801100a200c7cd839112160d243a0886f0c6e3f6c32c868f1fa63f642f2866d0bb53f7e7e28fab0e463ecc12a890b0382073c39e88c51ede1b7473c86211fbb3ee474a8fcb0f913ee63db8fb89fb724142d585b70bbd3f6634786931fa63e7c3e487d9122e3f5e46e88f89fab241c0d2831d118a3e4e16387c29f4f3f0c482803712063b5c01e8d991f4e1fec7bb8f929f4f241c7e189050ad600dc4818ed7007200f475b8d991b363e9c1df87110b123f147a98801100a200c7cd85e90bca24241c8890b069218cc7ea4f939f263eaa7eacfd310de19627e9c6930d1a3e7c7e8ce951d593f3e3d88f6f118a3a5436e8e791d593f362ec89910bb53f2e7358eac9f931ad43598ea89f1f352c6a08f8e9f8f345443d8d169f573eac4814fc592061c442c485c29f8736a46cd8d971f0e0ef44834fc18b1e170a7dfc01b01693ef67378e6d0dc1395e72b8ea89f7707641294f9b8ff63e6a7bcc63710bd3eb673686569f533ea47d687111ef13ee63da8ea89f6f1b844d286d89f6b0734245847e9f671c8c7d8c1cd04a93ebe7338e7d1d593eb648182571df21c8c7d5c5c3132217027d4c8050ff60e4a7d3c25303c2095a7d2c7231ecd3e8e7348eac9f43195c4cc86549ce339c47544f9f9176230448b4f9d87fe25942004f919216071c7c84f9b900a24241a283909f333a647564f97857a24227cac7cb13521f127bbc9030e223dda7c9c72304ad3e4624584809f1f354c6a48d5b1aa2358c6ac8d6b1ac235a47a14f8d8f7a1ad42c7854c9f171eec7544f87920e3e1c4b3831a9f1323c43be88569f0f0c7c4834f858d62242a7c1cec509653e061de89069eff0a3c12e4f7d8d623dba7bdc7110c823dd27bccf7712063be41c98589100a170a7bbc9030ff616542e14f758a3e21bc32b4f7385c20b6c7534f7187f6100c6eb84191d553a563e18e950f913dbe46286d69edb3acc356860f0c153dae13481cd04b13da6759860f0c7a182a7b3c1c104b93d9612e895904ad3d8e46a8f61915e21e447b4f5f8e2a1c7448b4f5d916a0d8a7adc903013a09a406f4f5987ce12a423c4f57900e203448b4f55869e0d447534f538b92240a7a8c105020e)) (q (ReplayFast.packedGroup 6 0x153c7c64e679206399c73185c09f5b1c8c12a4e739ce63eb27e9c86f006e240c6cc8039205a00f47e986371cf53f4e7e98d971b4a3c2c7bb9025102a241c6cc8037120600e4816803d077a0eec1da90351faa19d433486589fab40b47a985691f9940d66d380391b3236946cb8037007a3c2c812803b1b523adc6cd8eaf206a1d0480c5035920640b47d08ed7120e40d48168fa11dae241c2d38801100616cc8058fd5121240e42ee83491c9e3ab480f86371d96196434786931f3e3f5c48b8ec50faa1f343b28763063a3aa422b8f6d0c26126c80c81c103da09fc81550359cca18dc32c868f0d2640d44818ed7205a3f647ca8e4f200640cc46088bb1d96245c76388d311ee3d8442d88b12032052c0e08ff504fe3ff40f750338f9a3ee47369019050e40cc34250359d5a39642ab8f9512120b1c80c814b03820c7413f825508ae09ac48a849320693d4e33686770cb140d611181eea067172c2e785c4a0071e7c801502b84d624527e9cd971b4a3c2c8128815120e0ef41dd8fd310de00e46cc8037120600f481686371cf53f4e01c8d991b4a365c01b803d1e1640946cd8da91d6e3abc4378903205a3eac484900b0692200c4008fd30abe18dc32c868f0d263e7c3e487d9122e1cfc7e6866d1fad3f4e481902d1f5624248058349100620044838ead1fa618dc32c868f0d263e7c231831d058e21fc8154fd39d5a240c8168fa11f56242480583491006200431b86590d1e1a4c7e98565206640d42e88f52a06b3e7c4838fd7122e1f543e682c70ec60c7475484611cda1a127a9c5cd1ea540ce2e585cf1ea53dde4838d99006e240c01c902d1b2e00f401d8da91d6e366c75786331eee40cc40a83bd077640d44378e7aa06b21bc39b89030b1240e47568633205a19643478693206a405c7328fd90bd6404c81b8f9ea0271f343da90129eef241c6cc8037120600e48168d97007a36a475b8d9b1d5e0efc1de83bb120a3eac7bb85891002200c3dc8f530bd21794437902ea073396473085dea06f3b1c46b88f7110a1c0a81ad02d0c66196434788011006402c4848349205d40ce1de8904a06334a47618d2aa05f1cdc31989071cf6196475686931f3e40bc231831d058e1f343ea887f122d40ae8158916a05f3e7c81789170faa1f343b19012a05f237c47c502d8e221c8c8148fa4a0571f543e6502992ae0952812c9050512040a7ddc2871f75400e2f5881a9ce31c441438fa49eb3040c4824fb38e223eca7f7c905127203f27dac39312de0e3a785d0051b52366c6cb8f86a03b318463a4e8f99923b0466550279a92409a7e2c905051e03f27d3c9710901404e388858911ce19047ef8702a00b00e401d8037120600f475b8eaf200a404c40a8fa71f8a20542b580f51fba3f5426588e91ca93f16263890a9fbb16942d88fdd1f89395631b886f0cb239ec7f38e6510b63e547658fd90a9e3ab27f5cfeb1aa5409e7f58d509fff3ffc4844fa790de40146cc8fa70e6e1d0480c4fa79f4e00f401d8037120640142b580f520263f5475b8039204e18dc7e28e7b202e39847568fd90bd63abc32c8fe70d261a3c7328fa10f8a1f2c72a8e8f10b6236c47188bf122d3e9e7578eb71b3200dc01e803b00723e9c8029013203a242c48180f50ad63f3431b8fc50cb219bc7ea8e7b1cca3e846c58d7f1e1602dc00e829d1f6a3f6475685571212052c80c81cd091a385412a81ef12ba3fba7dac90b0f8a1f2c46483531f693c363be87949f230f647c8501d920615ac07a8fd50c6e3f1473d8e65203a3e52813d013200a03d42b58039006e240c01e87391f8a409c31b8e7aa04f3abc75b8d99007a00ec01c8037120640142b580f52026369c6d48fa7204e242c7ea8fc520423e847868f591fb23ab473185571212052c80c81cd091a07bc1a281fb08fe232436c4f599e1a00f401c8037120640142b580f520263f147e68eaf1d6e366401d8fd51cca369c6d48fa7204e362c6bf8f0b0f8a18dc05b88c90cb20074337829d121640640e68e1504aa3d644ae829a9e1b00f401d8037120640142b580f520263f5475b8039202e39847568fd91f9a3f1431986590cde40847578d99120e39946cd8da71b523e9c813890b1b1a362c6c08d7f1e161f143e580b91192007c0ad845907ce10cc786890b03b23d62786cf0d08220fcc1a984829eb3242c1f38f59090225c44844e8f9d1e39c2813c903204e400c39b9024a00715ac07a89071f8a40847d08e7b1cfa185c30d86331f6e40640e08e1503f609fc12a81ef04d612441da9002a04f240c2b580f51faa399480e8f94a04b1d0480c50239fba177a810cfcd1f8a407e33186730cb14076481856b1faa3f647568e611cc6155c2a78909202e40643a08fc51f4240747548e851d161e5280ec14b1cda3edc0e081fb093607ba80dc67d050e3eda80cc25712aa094a80bc9030e2216242e24fd99d223a4c3c94fd58b4e16cc7ea8fdd931217827f2c7111fc93f162d285b10bbd3f963208e7b8cb239ec32b4f999a7a128469f4e659cca3e6273fce7f1cfa19527f8c64111ce216a7eac5a70b66177a7cccf991d59404e80984c71216401407a8d7f1b1615ac78580b7003a0a7440a90131c1a3e9c01c8037120600f475b8eaf1faa132c8094fd590de18dc4748fe10e82091411e8fcd1fda3eac7ea871b1fce1a0c32d814b1fe2) (ReplayFast.packedGroup 6 0x3d54242508f915e22ac48b508d8aaa154c4848903074a036a845c8b512120aec1fd5089872a25ac1c75087920e0b741de9036a10b0aec24d83faa1070adc20c83fea103240c071892b01bd41fe1ce83b5073141f62b48f6ea0f711740b98432a0f31e0428b8794a0ef18f43218ea8a0eb0a5439e8904a0e709b412a507184da0954837c1dd03b63a9a768c3bd077e2414775c5690bb13c860bc82549e3f0dd44844ed9863a241a769ceaf0a193b3e32686471d513ba620b8f9c9dbb30e419e8c3aa0d741ac76e8ee91d9e3ca45678ed31db2297478f8a651e423bb453c4ed99e423bb476c8a7d15263bac5564edd9dc62be2835cb0d161641ac76e8afaa0d73ca45658f311e723b867718af69e533ca47708edf152641ac76c8a7e9dc32aa476f8a8f150a2a1c5538a9b127e2a6276fd06b14f62974836cf1d14c141ae78e8f1f14cd3c7678e906b20da3b7c77090691da141b676d8a30a0d741545205069a0d22414500852d13fd41a64ff90051401419e5dd8ebf177941965fa8ebd17ed418e4838c0305e63012830d061120a32f41e18cbea0c332f440a8cbe9e2f34544388d16a0bf35747638d5e9dcf35947648d669db33c7c5358ed920aa3b9c5244f1f9e3e417c76d8f16a0bf4154522505d920e2fa41638be6a0b70f5c7b8505996e608dc5ba505792163f247c5889aa0ab28ec2b68a3ca0a72a6454d86010bfa3ab2828c0950115413e3bf87fb0a2a1e52826c90b11661aa4451504b91a621b442a5049903a411e4348858a08b161c289850ca08716142c38ea8a083219c42c503f99f6107c67e4e778d0e39dc7268eac9cd3241472f8e690bb539de3428e770d0d40f6758903d011a022a81ecdb71b7607ba81dc855133a2172817c47f121540de4838f451d56404e0318f86a02f207c4108ea8a03724142ee901b1ffb179c7564ff5877a0e4a7b0cf51008e037272ac5c712053fb649b81f29f1f087c0a181f49f2f07140455001887a0f841fd503387fa3e6620c841b1d553f46483831d064224bc7e3c81512093e4e3d187ad1d59406e48285dd1cb617627f0c48907be121273ac2211d55409604e80da9eef219c3bd88549fab07bc49881f29f5b05147ce4e0d88360514200500580de241a731c6a10d3e245a7c5c7bd1f15369e6d38e63098e242a6d3cda91b36365c6d38f869e33162c3fa4f099e122422772cb4b0d821b4c44e4da790de398c2638da7164200e457d8d9915da369454c8f211da629746cb89ff1da23b8476f8ee51e323b64534803714de29f44818edb1462291c78f8a6514f22a4c5538f29159e3b3c7748af9161600f44f88f1314063b5478a8a2f14863c745308a7515222a8c7938acd1e623ce457b8b07163e2ccc8028a3b147e3c6c52f8a73151a2a7c7928ac91e5e3cdc57a8b03163a2cbc5a48e631c1a36a46cd8eaf1f5a20547ea87190e361c845a58b5b120e132c31b88e920560e241c08387077a32845428cef15122a747918ac51e5a3cd45798aff16322cac5a28b5716e23ddc34690250cb63aa47dc8e7d1cea16142b28fdd1fc21d042ef8fcd0bd6406c344888110fa0c747cf8f929eef398c4748637205600dc4818eb71d5e3ddc01b89030e362d2c6b28da71642366473881c1161e2cdc5898b41164e2d4c59e8b6d169e2e1c5b48b830ad200dc48180390e2236647d2828d175e1c6c0e08b371ce22c3c63c8e6311d2355c01d86372056342461289070e42357c5a58719177a2e243918cbf1f8e2bec6088da91872369c5908d8f17ea00f475b8aed1b36300c6cb8eaf1fba3f4466b885b110221f47f38d1f063a196c163814b17d23e5455e8ac11e563ccc5788afd16222c9459d8b4d16ca2dfc7508f990c223aa47dc85850f8640cc2ef4f99a0623a3c64689091f3231948008cb1173a33847fb849b03e60dac1128f9716ea2f647c74f778e723f242b488c51fba3ddc7e8889a9fab3eb440a8e631c1a00e401d8037120600f475b8d8f1d5e3e844838fd5099618dc47487390cb21a3c34983bd1fda15a472a8faaa06717ac7cf4ea18fba1f5c7564fd19d5e35fc76585850f6e177c80885e5111a3f427eac6371cf53fb631b902b1002200c7f68f9f0abe15947568fd51d523b2c3c4878b1cde226c42d88a30f7e1f0443f87771d42245a815c77b104e2152727c49b06c53f567548ecb0c7a21527d6c905077a241a72cc9031cce3edc72c8e5b0b81398e6d48d9b1b2e398c7c350218ef61e52729c31b120d3a1e5938b3ca0132dcc1128b74a06b1f344c687c69f2304044824e63807200ec01b8903007a3adc6cc8d9b1d5e398c485886f1f663e4431b8e7a9f233e4481a890b10de240c7cd90091cca1ce440a8fb31f4215a47438e531f02408437086d71cce23247568fd90f96122c1ec8353090540d648283bd120d3e467c8890a9d0f3994743877b0f2a1d5c7428ead1cb21f2a729ce531cde3aa2743ce871d1a1e527e9c7571d0e3ab42b087c29cc7398c7e98037120600e401e8d99206a1ce42b48faca06b24141de8906a04b1a34318860d0cb53eb6462861f0dae1b647be86b71cfa0954391886f1f41398e4378fd31cc615a439c88c5102a3abc7bb87c91d6e3a547568e6b0dba1adc7db8037120617946cc803d0072241c1de8fcd0bbe16247d6901e9eef23143da8fb91f923c2e31086d69cc724141de89069f1b))) (q (q (ReplayFast.packedGroup 6 0x451c8a48b7aa28f450c8a38b64a287450c8a28b50a2873c8c8a18b3e9e473cac7918b289e573b8c7958b149ddf3ac46c28f471ddd3b8e7998ee316013d866c78d8d1ec2240a801cd811afe3abc0348f7300693b064008ec12005467e8a083c8a33b3ac404981d70115427634b81bb213940463db85531d621abc2b290109f1b3ac42ad8f8ca337232c45c519991e61da28cbc3cf068146561e78130a3270f3c05d5191879e01628c7c465089d46362328056a317134c1e64f0989a604ba82fc4d106fd3c5e268823a9e3b13440964f299e523c7282acf291516415478b8aa09e673ca4799905f151940c68188f08a2af455c784515ba062456a8c4d15722b5461e67b8d06a30b33e4682518399ee34128c0ccdf19d945fe66f8ceaa2fb32b476a517b9916327a8bccc89193d45de6458c9ca2eb322464e517398c231da8b8cc35189545be61b8c4ca2db3c946104ef797323bda8b5cb9b1ded45a65b88b84a2cf2dbc5c2516596e22e1a8b1cb4716b541ae8358b34a2c341ac5994f1d95163cca794cf291e3a298a794ca5f14ed3d0e6ab8f429e4f35547a14f319aae356a79ccd551ab5457e8af8b1c9dc3457c58d506ba2be41ac58f4f359e6a2c0a8afd15f1dc23ce47988f271e522b328afcf351611457679a8b049e8735647a14feb9a963faa784cd3b1e11456e69c8f08a16334dc85851599a6a42c2818cd132061455e6889030a0d3343c83450619a1a41a2789cd0b1e253b5665d8ed49e2b32e478a4e8f996e3a3c8308cc29d1f3a3c667515598f6454e633915198a6453e61e9099984e41768318c129e4b2f947924f2d97c63cb2797cbe11e5d41965ee8f36a0c73cec831906517b641745f55065a0ca2fe2831d063180d3bde5d58ef69e832ea47a04f3f974e3cfa833cba31e793cee8a68f3b20ce2e8484c8bb0a0cf419c5df514d9716452e5bb914996c2451e5a691459676450e5928f2396223cae7718afc9e672a7c82a4ee39e2e3b8c7998f2b15822a747914ee39dc62bc278bca8920bf297c5394f1b93e23c6a773c9ef1e353d0e7a18ee720be358a773cee71ad53d0e7a18f1720be358278bcee71ad140c68188d271e2e3472818d0311a6141a68348d251e2e346a834d0311a5d3c4e7898d231e2e3462789d0311a593b5676a9061198d3b567478cd29e2b3c548308cc49e2b3a3c6684edb9db641846604edb9d1e3332792cf251db641745f94edba0ca3002792d063181d3cb67968f2520ba2fc2792d06517fd3cb68318c0c9e5f3cbc796905d17dd3cb68328bfc9e5f418c6054f379e6e3cbc82e8bec9e5f41945fd4f37a0c6302277bcef71e6e42645dc4f37a0ce2f1a7a0cf411e6e42645db4f37a0ce2f1279fcf3f1e6e42645da4f37a0ce2f0a79ecf3d1e6e42645d94f37a0ce2f0279acf351e6e3c9c5638f2e9e6b3b8c57a5055a0aa3cd47968f25158541567718af29e373c6c82a8edb1e2a3b547899068a283205448283c7120d3f4e7428fd2a27f126c4844f818efa1e0c7c0838e9f2f3ac40558f96a27b099c0a481f2a27705e48395139874a24227e3ceb10122022a89bd13707863f1a89bc7df07293e3e75983dd027e04e2845c8b321153fb610f81431fda3e3a822ceaf20893eb620d8fac9faf3acc0bd815302713b267648fd69fbb3f744824ff39d6a3fca89aceb120213e963888fa4a26741d414d4f6784d23d9a898c9051b56368c081512f84aa252c12c512d9d76106c0a781a9028a05aa895c90b0906256423e4fef9fde3e4281cd03912093b96772890aa2533ae4068512788f2242a892c48312153afe75f8746a2470d8c48451219d6a1d5288fcec511a1447676384d8a237037c48151198b86240a88bc5c1120544562e28902a2273ae42c151118ada23fc057510f8ada23fc056510d9d6a0aba885ceb70a8144267598138a20f0d84484510586ca2422881c367121144061b58908a1ff0da448450fd9d62022a87dc0e3120543e606d8902a1ef037448150f581c2240a879ceaf006943c675e82d8a1df3aec0b54ec39d8611aa876ceb7010543ae759860aa1d33afc15650e78632241a872cec711ed438e1908906a1c30c5c48350df913e242a86ec8a31215436e76488f8a1b3226c48550d7914a242a86ac8a11215434e44e890aa1a303ec48250cf88f6242a866c5df1209432e758854ca193178c48250c78bb22412862c5db120941b676484e4a18718dc437865a9dbf1a4c439865a9e4f3c9c76f8aa3154a2a6c54c8eed21863b7c5518eed15322a6c55285ed150e2a2c53a8a5d20d9430e481810d150a2a2c53a8a5d20d93b7e76f90c3218a3b7c52e906d14ee297c78d90551db63c5476a90691e2627bc49689f0a18b3b7c5388a7514ba41b2861ca6f14ea297483650c18512097a85fcc8d1d42323a85ec2ed05ea3a9a85dcb210d2a2c8a85cc3e31d4d42de76484bf09c942d607f8904a167216c4d38852a0d341a45014f099e12350a858cf091a813b7e76f8a909db73b6c5175055a0aa28fa857c2dd120d42b60e59050a157347c2318d20a15307c44a281f4a14f117c22b8914a14b30e41968c3aa0a33ac41a39050a1472dcc3768b749e1f242415e8e851d223c3a850cb730dde2dd284fcf4d074a0e5a84ec699037e3ab484dcebd1d5542665d790751759425e5c08b7312b62dd284ac0db1205424e15d8362a123) (ReplayFast.packedGroup 6 0x42ac8345061a15641828c0d2d7230145fe96b917e9e2b48c478a4ed5a46232bc76a532fa5ae336a996d2d719b94cae2c685911d514ca640190e4a64f0af448453258b1a1644765532382aa4422990c2891ecd4c7e21488711ff54c76386930aa6373aac7cc82b907f94c660bd817d1d4d4c5e7558f99056e0ff298ac5870c9a3b4a989c5870c9a4742988c183030a3a9a987c86110ca245a80dc9051c5a14a480d530d88623422985c7370c961c0a984d0f51252446a983cdf31d554c1632f89950cb14c0e48183a7008243e2980cb73046a2dd297fc4cf11ce44ba97ec2e305ce3a9a97dc909013a126c88352f992161ac446290d8a5ef09a489752f582ea41ca979c909074a3ffa978ca9b0bda2a62977c4cb1e914bb638d8656a5d70a2412c52e99e363b9c79590bb1d0d4b9e193832912294b964838221043e40dc971cf4525c30b0c87152df8a4a143c769524b8936492a96ed0a5185a4b6e6088c18a0d7310c62290a518224532969c6d9133e1b5a90bc86f242d4b6613484c7225d4586773916125b22c3c92d92d320d54b66770906aa4b7496c57d52d799aa471466b4ee7957a052c55f50aba156241a78dcf1b0a463b9a919d233121148c66598cb124624b564028902a5a73cd48af4e978b32158c8655237851e48da955c177255541e628b90791d2e1e5a968c179259f116421952cd8b3a14ac8e552cb9f263e1a964c90304da00fc87c52c782ee38d2962c05f1b4e43ca961cc2518594b060bf818110a94afe48191c724714af67548ecf257716742958ed2a5732a6c0868a98a56f0e941cd52b5920a4ace2cc859d1d514ac674d8e930f894abe34892ad8c6e4852955c0691c694aa6472881d114d449646288c922494a9e74d8e930f99431e48587b1254538d601f90f29c83390472490c49c6f38dc71a90c6a54b433471f90c6a547242c462922aa543262c88a529f8bd217ac48b529d9b4e0174879529b88b610ca705c3fd07f6382c90451358ac644d294cc9030e36147c7d5529790de3de294ac85110964362949c17f25230a3c80c528f90ee18747d0528d90e21e5a945c87120ee3fea944c51f10de41dc73d5287856a4a02942c7971d2e1e52941c63724e54a06162910ca4ff010c879527d920a15a47e6527b84da05e412b527986663aaa93bc4a9090949d6055919ca4e71a3430b8efd130e197a938c435122938f61438e3ca4df1a34756526d918a15a43e1526b9fee3402925c09d249549a66788cfea4cf2dcc3788b74a4cb111c82a4f83a412123c7c15055892a4472776c5630dad3ca67948eed20a9498e291851f21f1498617382e32471497e77385231e35497660c8c2c9b4b446c6d290f8a4b72c840d68b22a4b33abc7535257881a259c208525599c633c2929c6f51d594946444888710a9484e909865aa49f3ce4793524d96962d4a925c14903d949262458484a48f2dcc37a8b74a48b3d444824e798dba39e436b524390de2152920c2830526482291fc27304da21bc77e523d85e20bac753523b83aa075c75352398392072c753523784da05bc12b523598ca31b2919cbd7057a2f62918ccb1235a32ca917c5610f9239ac36e5209882e4822916c8c50ad241f473c86dca45743544d690dea4471b94911522995362a6408f81251d55489e8758ea8a44b241414790d0a4471bac48b5221990a326290fce4d1c861a2a90ec5671d5139de7168e291c8639da90dc3bd120938f60bf8252a37301ac8dc4e459c8a38f48625219874a0e4290bd07710a94856861921393261962908cce719e63402907c28f241b15a4482520b9e3e3aaa904c4151229481e7218e4b218948163748eaca4070a4448a520185e20bac83751ff872a25b41c851fd8c6218d475451fb96a62d9a8fcc86f0f2d3e8e48285690f923a547d190cca3ef145c75451f58dd2158436e4e479206146c3cb8e471c96262c72a51f3874a0e528f8c253129209628f7c51d0f2e393432c51ed814a3e428f5c5111da547a630f86e70dbd479e48285e50abe43328f2c90b039a478e24690cea3c3147c43b8794a3bf159486551dd88aa10ca8edc71123a54766482828921a1391e7258e472229475e75491cf1da5475638591d38c661c0a8e8c5151da5473e32486451d51473631f863b1d51472e28b8ed2a3930f741ed8ea6a38f00fc81251c590560fbc48551c38eb644828e0c70b237f190438151bd893a122486a50b987c242e2812c90304ea40928ddc14908960aec842897707f146e601f817121e546de485848b03a2433a8dac2b5221946ce0d481ab1d5546c604e9122a35f12242425093921212744848f4d0742424a8d6c3b3121146ae17b82f91d4d46a64c289030a461ff487c809d12113d8e41188251d513b1e3fc8ec70e3a3d8a87dc90321f624cc87b51a79d563e640a6840e9db7336465a8edaa34b324465151a398d2320a8d0cc6918f9451661f8c54a0c7418c614514d982a30a2832cc15185d419e83390649e7b2de45c64f3b96f22e4a79bd14316c5452e5a78b62a1332d3c5b44f239e462cf2771cee31631454657f8b18a2a73b8c589515595fe2c4a8a7d14f22aa324a8a7d14f22a631fa8a7d14f22a231aa8a7d05d229e315a82ed05d2132310282ed06320ba30aa831d06322963cdc79d8bdea0c7418c60b514ba2963cf48a68ba4a29745248a58b8ea293)) (q (ReplayFast.packedGroup 6 0x5186346865a9ec7387c71186310c2218847b1545f8446087448a545d9b12360c7aa545b81524f12a2cc90721c624bc76c545790c621f442f54558d5a1abc754545398723e4c61d5451920e118403690e0a89f164c765508192060414840544d92161ee486c544b920617fc28d9116a89324141de806921e6034c77c515f973e501c5ce5181a302457c9138b16a2bf457c597522796422c8c4a88b0e9ec73d8c91354478bde17d47564de383da378c0f7544592a607aa8d4c79923521e72a21c5692705510683a8735203150fe2b492a4a87b0e6c1d4839f122943fe6f58def21fd37d66fc8df521fd3d2e4818f4b1d4d50ee160910ca8731dfc8f554378b2e166c75454358fde4e741c854339d5639d404d93c3a7724eec9e19128a86334046428cf319324fac9b4542f84da40a68148256a85b0ef491e8fb4a857099c91c8254a8531cd42c490cca84f41d414386dca37f239c39a8589237d50962c487029f871f447e154238d1a186432e5421901e507e8a08392a00b14b48028904a83b02740f654139c42504aa0dc26904a950663ad91e0a82f051c1fc53d79cc24f5aa0ac1f3126e07d2a09d077208944665b9823116e945963c287871f9145a68b4916516e62dd45b5895b16bd398688a8e612231504648590d3134a435aa07c5970b363b2aa06c1411fad3cbe5428a5d1e514cb661c87ab18753b5676a932ca2ff3b548bf4f3f9e7e3cba770cee1165d46068af8b30a65b4cb48c04f25a65a33a2747ce8f1922329a796cf2d24663c94611540b9e5a307a997cf2d18393a3e747932e9e2b32ac78a540988c6241aa03c27b0e46240a95ad36504ae0a3c95a51579c4a455aa02c2692472096298ec58926394a2e21d928aa8070bac1a19286a363242424d91b09d9321fc764535f893e4d7a966c6352599406e715901aa8030f6c94353ff92060e947ad4eef9afe3bba9b6c49f116d4fb617693eca6271e04989537987d64de29b5c52b26d54d263d99348a3871eec8e1503f99f633f481f936ca4cb0eb49325151a2ba4542915d22b12154ff648280a921694fee35786ad27f31e1c3c28ea8a7ef21bc94253f5918a43529f9d1ff120d4fc62ca93ef8e661ac48ed53ed87d24a029f5cca91e294fa611e8390a7cf05f49f2c06b21e54f8e135826112294f8676590d8a7bf21bc9eec51f0f294f6e35492a2a7b347249438ea6a7af4a1475653d58c2a43aa989c52b26254c562959314a7a748ac4854e3f80d23e42724ce491c7e1a2a9e8c3fd0806052c4388656a4ef076493b53cf84d207c29e6c6a926c144ae46488c522560f6448553cb877a0e6a9e4c90505120ef485a5017a02e40ea918d23122fd4f1e9d793b112294ed69da8908a78b241485a892f1eb14f0e6db8dbb03e14206481809721014f0664a93bfa65e329474753bd907233f27e2c90500da3f129ddcdc31b9207c29dccdbf1b8a07c2937c69124dd4ede39a8702a76b32341bd8c8ea767364c6c88a9b153248a4087890325e224129d8cc39275630ea9d7cc3b18720cdc48353ad866e0cec48a53ab8676241a8d2d1a525ad4ea698c9290a74f0e8448453a5821a17f448153a38dba265c36d53a18836054492b537d8b1e154c353937ca73f05d40bb8ea6a6134c24481539d85e6241a9cdd209023a048c7cc53998a3e1c8c32b53979bee3aaa9cac1ed1b8207ca9c9cb5f21462d9c5be52ed8a3e4bb29c8c49b013a07da99bc90314e24cda908d061265a48429c7cdb923654e36022938b8356066a764c73f1d9139d610f8e74a7130d142468484a70f240c1d291c712054e16346861f0d114e0e9528e791f454e062b386b51edd4dfe3d787b31d514df63d9856721954dee5b98b7521421bdc48b537986960acc16d9280a6ef06146bf82e900824dd282dc49b0572416a938c43924e1425e5c1909716be2d9a90fc797250a487c7565023a04624129bad0f31d4d4dce31a93718a263b4a9b7d267248e3ab29b6c42112294dae31a9044a6d34cb4673536792c2440a9b2c5a30b423aa29b1c56d0f854d8646288a6a6bf24241d7809d22054d7639a86d6a5cb450440792e512093fbe0318feea6b7018c7555359828207b28e1c82323854d5e13a81eca6ab05041fd51c38ef2470a9a9c33912294d463be9296a69f09ec0f6534d8ffa448a72bd0750dbd36e677c8db921a13a3671d8e8d1cad4d2e1d2834923fd4d262cc91dea68f43e46df90f6a4f7132c93d51dd886a47727fec5e51ff94d1615d8f5c9bab07b46ea81f0a68704240858914a68337e4755533f8e6e475299ec4cd098a434a99dcdc51b7e07aa99cc2c7120d4cde7948f3325722a1299ac48b24ed3b6e7a69218a2fb123489151579ec6470a8a9c8011006245a92fcee7161e497c538915321763a1a855d0ab22ad48c6918917ca5af4b5c9188eda9e2742ac7894e8fa4623a3a8aecee722b9419e91990669e5f48cc79751499dce3c6c8a48b929e5b48cc796516da46645b2770cee71dc13cd67738f349dc73c6c7738ee2a2bf3b9c8af50639e363b9c91990629e6f3b9c78d8f36a28f3b9c78d9146a0bb3c6c773923320ba3152999cf1b1dce454a998cf1b1dce45245c64f239dce3c6c7914f2b9dce3c6c7954f339dce3c6c7994f299dce3c6c79451439dce3c6c8a18b68a2c745848b15189a1564622818d0ab2061456e855915aa0d3) (ReplayFast.packedGroup 6 0x443615f910ca9130b9ca444f97812a3e5a833c735254954ce0529532a6634cc4833559b85ba0e9ca678973297152260b89488ab331cccacbc6a30e0556560559050ab2731e4640501b920a38b480d4f3f868a3c0a8a4d1491e7d56463cd89a70f25525e1339496ab1f163c2c98ea8ab1b0e947a691feab171e443c78ffaa97f0704a5f55899d0e4262ac3c2dd1fe93c66472877d101e3c62a6cd0611e265362a87cc452a1d5616481804b04da43da860d39f2181545e3259516ab07428c5be558187420e5a994c8d310d61c7c994557f9e8a0c2293fd2fd24fd3cbe7978f33246e29ba927d4e3249d409e54d8115153142c68188f1329c642c479890271e8555f6201894107f955ee2248487075209f488e55798096112c1d392fd061142d62b68f51216955de75d9474aaeb3af4a235063a0a6418aab9c56d1f2155c69cf8254aadf0a5c8684db19b6243e2ab6cf2519e555ae131825eaad330b4aac55678922105c1fe5565a8f640245be556382424e6a955c2f1255555867658ecf2165557e5ca8f40aabb2caca85555b82ea5242884d2392211427684e8b22aab3310ca87554faa1e2d9c6218b7d2a9d555e8aa8e86aaab07440e98ea6aaa7148c0258794aaa3074c91e554f985a2e4479f8c18aa9b3a1c5aa554b838244f2aa4ce8722954cb661c8c3b265a1e9c48b524fa49e551e7899545a162409aaa1cc1b18595506621950f18d954fe0fd81f6aa7b30e41998c3aa0d741aca87553b9dce3af49b7547b96aa2d7c9c98b6728f554e67588eceaa6f2e4479f55359d0e2d545b35533811a43f2a98ca6f1206241454292f11e6d54be24b8914aa5b146c3cb552b84ce52728a2c68d0c32196a801c041200550e62939438a6ab122c9aa5063a0c641748a29529a14a3042a93c3a9223954968a691449bbf094c6ef8254a8db239ca3655239f9244d2a90c28904a546fe35891beaa3f1acc875c62121d5547628f886f1cf5546e31b886928455466140826104b5545e47787330e05545634885190cb1544e8ba9230a29f2c3c8a75511839e1ac41338254a7ab191c31093d4a29f4ccc8a755038b121654a814feb84fe097aa6cd031216253628a7d0bb1d0d41ae6128907183630b48354ee796e6536c5ba501b9ffa406c294898d2191442609e9108a3c7242c1a291e29e37054487755059b4e5412919c6a722694b5e1408256a2bf0a0c48a54d9a9c6409c9275159a2b2409a99bca5d266d5386a708a5d29b2457c96b92331e363b9c8a78ca2a4bf2974a6c925ea5d3536452e92e8a28b53848a2514994ba53648a45173a9c245ca80ed4e120393b8e52e8ee2a0c72974a6c90629e6f2974a6c8f36a28f2974a6c9146a6672974999533194ba53649984f2394ba53647914f2b94ba3caa794ca5d1e513a1ea6c8e86a287536452e9142a2c753648b15161a9b245845a38b5ca9c7538c7f55027a9c6409aa87d4e118b15436a6c8b42aa1753645a05509a9c23172a83c49f0916434aa82c05b21e5540e48283bd071d54061de838ea40b1b9c90254ff8086400aa7ec13f221152260219488a9f723bc2ca8702a0bb5364a708a5d184a4172a7cd00916bd51ee5bf8b4b229553d6a7a947aa9ef21a43208854a9eb027448454f3845a245279dcf3b1e7d53c60a0947ca9df219c40e8854a9db37e46ee8eaaa9d71cd435191c0a72f371c6d69396a9d3147475654e7829a04ec88454e5829251f2a71cd451192351aa70cc4f12120d24628509796da425aa6fc6231192495aa6ec86f1fe1473e8e787370e05486e2c4921b1f69536e11a82311d55536659b81cf1671535e4858489068a433aa6ac3a70721534e201894507fd534673a90a8a277132c89d54cf874e4482908cc99242153369b48cf2a9971c5c75f54c5875e5312a61cfed29853cf679e9066a98f0aeca6354c984de4992a63c489080553160238308a98739d4755809b03e9530615d83f8a97f0a248f854bd82f605f47aa54bb95362a642fc85f7122d52e61de8392a2430ef41cb537f9d524dfc89053a78f721ec49d38396a96f1fec4028398a96b29744828a8525e23caa799ca5d1e664cdaa3bcb5516ce51daa59d32f186148469f59210a9631dec3c08ea8a95f3d1411592e6a95b051c0f74f339e663ca49788a86a41b45041de920d1f2952ae7588ea8a59b1dfc96654a9a80e1bf412a54a7898e506aa52c3b5073e0e4aa51c267039a3c82a50ceab05723dc2a43c903020e521a8e8c59323a1527e79f8b7d172152760e684c704a9526e9df8ce2a1af435c86c54998512525e0e0825ca92b051420d83f8a92704fc1fd4dc3a246370c880549182aa3e3a79fd15f1e7d419e8af90669e83457c7a0516ba2be45aa77bd15f1ded418e8af9062a0bb457c82e548f893605241fc897707f5435e4d090d6a53f22a494f548d8b161fec3fa51c9a3923e647ce548b850e094aa44c06721e5521e481804521f54d863d89360a90b23243d888a6a44b24140369224a90705241339239012a07b2a40c90b11d61ec486c53d590424f52a3fc14708361002926cb81212e428c9264e5784ae40a472b547d893607b2a3dc49f116607b2a3cc423084a3aaaa3bd00916f951d661c8c3b1dba49e2a39c65f130e1972a38cebd1d5951be475946d8d564cfaa35c09701c951a69758904a8cf3cbc8aa5465843e07caa31cdd70805)))) (q (q (q (ReplayFast.packedGroup 6 0x4c2e473930aa4871904921517b990e45ec91891832312538c8ac90611a0233cc9b493eb2b26326a7f6c1c104ce3fb2b40c8672075555e5878afb2176555aa0ec269091a0734a0e567f991e323438a871d2cf559f60e6848d1ba9433e26488e5219d3f463e48fd10f8d59ee3e987db122d499eaf392671e793a5e35a8e96a9c33194a705625ac4a3aaaab2ceab056e3dc287bc903008e041c87b5583ab0655927acd65d2a6d4d8e9b18f58acf3325c9df4fcb9d2a3f2ab3bc29728b559d6730926eace70ad41fd5671865e517ab37c099261159b60499308a00305248004ef592d2439a786c8671e1958aeb15879f1de93dce7538f732cd159ae35290eaacd34c649f2536792124d9c8824dbf96a62db49264f6584da3d927c8cdb71f22371c6df91049b6f36dc6de9104accf4e743be8fb4accb45044078394acc7241475380691b7159867cc8f1b9d5639d478d565fa73a53bab2ecf3322ba2c5caae8b552286560c74352738c6649cab2dc51f10ee1982b2cc3a52795595e4348854acab242c24583d9219d594e48283bd2449594639a922cab8b451cae2556f920a02acab7535781224d5ab27c905150e4ae4999564d8aba432ab25c3391d854b561d592d4abaf203caeb56498d624362b23d0791d593c663fd87b11e3159160e592f6ac87073c97b5641836e1962b1fd23b291541562249054ac7b12ec2608914ac770d14a265639851248ec8f85609a11e5822b1bc9051f324824030828502223be279dc2ef243553e613481c125d545265388903120a2a1c95c93309d0f3ccc8ae8b172aba455474395651696451c8a494f91e7558d622092d0ac6710f496856319b1636346c79086ac5f45041de91e6ac5b1474982562ba4461e8477a5629a4f2589e16190e6ac4b3e641618412a787051c20d83fcab8f1e9cae34fd59faa4f0a8edc73723b5549e21c84b704f2549a9abc14926ad588e28f8658a4f30cf493c5463a8c60fea6e8cddb1ba2069a870c147046207aa6f6ce531bda4382afcce9524093d567aa95f8ab2f1cd4acb5621901e4a92b0fc7350d625092b0ed01d22e952be192832b295d586e14c906c9dbb0b0c1928322a54b4a947d1553d8586102a9a9ce75066a517a82ccb7316ea4164773822d066a4d4a901c281240552beb0394ae9fa34ce47e84f27aab23c9ca9e8edd1dce3cf2b0cce7b1f261e5ab06d4072c19585e348865aac2b0b0c755549b992a526c93453c39cea4f0c75554258e2250929fac90b0d624fd2b09c17f099610cab08d33924d9583e0d78914ac1b51149a74dd79bae07aab05d141077a4e0a934ccef1fee49a2b04d11f122d581e119822f1d55571e3d589169e5b3044aac8f2d2762571ab02c14f034d580e36c89a30db54ef69de8cfa9f8f074c7e352c3861e30e49614deb9bd637c476c53c3812e4f0a83dc44120f558068a890bb2ab957fe99c87c2a8b72414082945aabfb37ac6f890e6abf7053c20d92569fab087c7ea55f9877a0e3aafbc51f10de52c43ca4fd5828e3f52afac4c911ce242aa6dcb7d1e8151c6378947129b557ce8e28852abc73cccaf155f18ad21b72af7d3bb1d5557b61369073039e395aaf5cc472a1154c65378903120a2a14a9892f12bd33cf48519330abcf4cc479b90a31e7957960e7825cabc74544aae55e1905a1e52aefc1dd23e14276923930121395776a3a8eb928a5576e7948f33150e4c4c53855d9a0ea47c2aebc5690f91406e80d8eacabab241c61290a52ad14106a589040aba741d4adb55cb8e66192cae550db901a231c39d90daaba321747fd864d1d953d0e75b8ee6aa4f125ca9354e3a9c63d0aae7c77d11de215aae6c6a929ad572e38694faab931ccc35195b6ab8f53cc79e55c5a1463ceaae1ce2b2035570664a8f14ab7f0a1ca4b5267a4ce414aaded40b186156ee64b8f14aaef55dca2955b78c3e1b9cadb55b9931e1b82793cc25120e306c7968c2d18224294aac4f399e723c9aadbc6e1131e47a29c9d3932a6d56d654d94471531401e8f18979200d56ce4bc90ceab630b749e555af9e524552ad6cc472a1956ae63c91a0ab530d3c1a89570a00f0d14803554599ca33c4681906120623ce4aa28f269e27123404e81f0aa8b55147898ff719fd569e6088f2caacb2d2c5a990992ac945ce6438c98a5874b0caac4f2da0ca543c612914ca16333fc85853319696451c79e94f9266152bea57822925cd53ce5b98b7520b253ca84ed09d16413d969cf8f64a5532314954544985e25122a91ce251c3a548aa41cd871afe520a8dfc711237d529e0e694a69ec7389c3598f62a81b0f740e4940ca6ef360c6c09376a2d745ac7964ef79dee3cb28b6d16b22d93cc677b916ca9c7538c7984f39a9c63ce2a84d50922e55696a848c72aa1b54246384ee19dc254328c0d1812a193d065cb8f40aa172cb4a8553d1aafa4f4295ed3f92579486e2ca921aa8df167ca375429a8522412a09ce1d2825416e6c98d8f20b5455e7109156ab470f5c0b9843d25355686a038724aaf712d4abd53d58d4a4f52919c553246552a60e794a8a3a31dfc8e8540387b6500a788d3391e2153b66e494eca8ef51dca3d54ff82ee53fa908cc8524213fbe48281071fdd430613690c0a453074c04881eca3d7149c8f5557595362a64aba9228ab3f0d141d291feab2b5654a16535d8ad24d72acec48b219d) (ReplayFast.packedGroup 6 0x5b5683a873304ad5b4eb198906ada323244628fa6a18348ec86056cf813a59f2b66c2f92a095b2e2b692d2ad9322ccb5055a38996568c1778906ad8f0e94b3756c5811e029487e56c39f5a3c1ab60cecb1215535617294d4ad7f242c83795b2a1bb127c23690dc9e3f0ae478f9106ad7b3f244629382a5c74b8c75556bba73e41ca7ddd3191f755ade0e796b6ad7309a491c825cab5731b48bd53bfa77e56ac64b4e378ad238dab5bc47521b15ad626182ef2d5d40bea7c894d26414136485881d209956ce48595b3205d5ace1ec8f079d563e6478356b191ce3b2c92156af868a5962b56c29700da069ab37c9031ea259bc7555693ad261e72b55cf8b1215492e13a924aad534a7475356a78aa21564865569589365a5272fd47f12c64f0aa8bc6b12a2d5676ace890a9cd739ac72f86d8a3af3aa429591d6ad4b130c7f04ee19dc22c848c08f3515f6253c59156a3920a240c2f68128a24f241448185ed02554836438844c9e0b240c2908f04acbb240c29088fb00a15a66b4c8902ab8b57147435335838e4cd2b31d66312093c8e791965cacd3360cb344f599e463d62793cf27120d56a64b995a8a5531ec4954531d8d564c72713ce27241959deb3b8904acbf0bbcb2f51db8b12476a83dc2df20f5401e803890aab971a8cae54fa792163e9c89356a1921643744d490d29d2f1ef474b55b9ab721b7a8dcc2f1237151c637a9470a65322bc9945137a5aa44da905d20b1919411e31b9046a983127c845890912ee5302b4fc52321f15a763fa87f7211d38f691d8e3cad370bac178923b05d648f49cf9490a39f21bc31b8ffa9e232074b40508582924212b26c54f2c99421622590849e2b3c5464b919998ca46828dac875115a4392b24d64912153c3e75d90bea53f22b494f500ba812216a872c72121c946aea2a90d29d27240c6d28fd4a1ff501c38882589d831f3c4058ec09efb3bcc885531d91ce4c72800c49b056a40029eccecb1d5e4f62b31c3bd2cc53ba62098947081d3f96437851f1fc9483683b886f2419462e1d1839d24113c1e15c957ca88b052424d944529c9482e64793b524153cee937865a9bf7132c90c4f4992120aec8d8530d81d60392ab1c9031d5252c48218515250a3ff488a5315a62a3424b198906a7374e6cab1811b1f314c5648487b1262a240c3dc8d0909964d2c90c82f905ee4c347a491f3074a37ec48487b1262a240c3dc8d090996486417c82f7261a3cec8f94dfba7fe09a404e92391bf6498c87c8da504be3c1c70a80552316467a736c90312120e949ff8269013a126c6d292f328fe371ca504f3b92064ffc134923901de097a98ac7b70f6a1ee43d893151ec63aa46849313120a3cec483531592121ec43dc93151a1239b47a453158f6a1ec43dc8d09262a3f2498989051e76241a98ac7b5262a1f043db90771dd23df483a88e70d6246fc38889050e0643fc9954f7d8f62342483a84cb1efa3b5c28f886f12121ee47498eb3105243fc482809d126e02548d58fb50722402c70a839d06be3eaca038f0f108e46d4140912f03c60f5c7054f0f9fb21e54787876123323c42749c7b50f6e1ec43dc8e931d5139b62658d08a36b188487586530d113a4e6849313120a3cec4834e919d223a4c3cc4ee98f6a1edc3d887b91a123ba48da89051e76241a8dad3131d513ba668484cb1efa4c5499c89090f723acc04a91ab1dd246fc80c842d23693ba668487b90f62241479d8906a36b46d49884f7d8f6a1edc83b93150f821ec448489a90f7234247be8ee910de4834414849b0d6639b48754ee9920a3cec4834f7d8a3e21bc4838f7d1a12132c177900a9efb57dc7ec8f0f0ec2466478850ff8d6641d414486211edd39b6736814b0d661ce487f86e31ede255411281eea41b183c97650ff8d661ce431090eb1ede052c0e0947c9e77132c79d53e9920a0ef40368db8ace712dc88e530d9a1210bc9869218ad3324241d280932d2e4c248818dc7260d4c5698a9699120e41d47dc87b71d961ed47e48ecf21d6052c31087b11a12132c48487b905de5404482907d12ae09fc10981ff051659cc7dc87b71d961ed47e486211ed159ce856967305de132c83f83d709364b3c0f781f324e24fa47b1835f2acd5a663d88d09099624243dc9699120643fc90c563387ae132c17796329e770bbca80569992121ee43d88d09099643fc98a8fb90f6e3b2c3da8fc91f6a0e441d1839d2d323cec3df920d120d3cee76790eb0296188468484cb1e76450476790eb0296188468484cb1afe361c91c80951efa10a42168f631f3a3ba424d84151bc624541dd89069efb35fc6c3923920323df412f88e728522414a038991239d3ceeb39901911ce1ccc7b781c104be501c3818f3b120d59ce6848429262210b47b1849b2ce55a663108f68a1ff342417789069efb42b480c856d01561ccc7be4df59bea43fc207569792120e940499122ad2b026c0f75693930a1e6298ac7b11a12132c3dc93152d2634241778906ad275404483564183565902b48c2892476094a98acd09262a0bbc4835315920a24243dc87b11a12132c90c89030f02144c98a568f856a0ff2b46cead1f2654b2b45c909091a0d148915689877a0e5ab43c3a522415a16b42890a9deb241c230806d1dea5142981d3031d4d53de40e94f6ad0b4fd44d592f8ad073a9c98c806b034d)) (q (ReplayFast.packedGroup 6 0x2d7c57d8f2f1e6a5ea491597ccafa35f448ae9181171240bc0bc817f2f52555c91597cf1ded5f4643789072f96566c1d382dd22425f44bb084cf0f72112c0a48855205653048d557d1a2ba46045c48afb2c025ed477b955f2f7e555c0be817b21ed46ae3c091aaaf9f5efcaaf57cd9dee4934aaf55079e6629c438d851f1e522a1c989886f120e541cbe5c8e50efa2152a83d59b2ec20e9c16e84cf224240ac3dc94552a0e242486991bb2f931b4c32b57c1a38a5f02be3cecb2f8b3e2ca2a85532196175ca465083a38a207484157c39e6629c47949011150d5f0640e908512115ca67998a711e525ca45434eff9e52457287bc9091e9a3d22bdfcb5916aa425a840d08116965c4448483af013a126c15d97bf21ee3bfc8e28f9927a15efe462944d1e915ef67948f33150e4c7453857bb96be428cb9b57b9820a026407257b7a37e29c2bdad16116b245a2bd9cfb925f152be1d3816f120e09b4025828f00da0ef4bb084bb09823e1ca3594aea49b2d645b5924caf63241454392b91dc55ebe7a880e4af5b5ea41448f66a08b3ccc5388f29150e14ac3c39044af573b2c87557a996be45848b3916921462d2c5ab57a787ae5d4a785c7331e153ec61338fb09f1f054c7c755e9a28e57a2bd2ca9b0bf22a627f2d40908563feabc7c9032f1e3f949fb8eac9f2f0d1c7cb51ad920646b488d57a3920a0ef4ab757a1874e0b941c953639df245049b1535587ca4d52ab7c90500da55ba9abd1192dad55566c38d7f2aaa4d5ab43d39d2d0e241abcfc4b507460e52a7ec62329f9426e9d990272136414a9a6c7990f2e4c9c9a64ebf8e2a3afabcec08f014e0d1c0eb90fca0db12ac836579b9b26362c1348e75012e07048545799920a0a24a2d51e592163d1c8f257978e323afa833c905286e419abcac569101e1f0abc9c51d0cb15e460a38e75272159b6b368902ae571a8c382972aaf1f240c28f8e60a01b241c177900ca3f352c48fc578d839e4a8abc5c09d28f95e26483833121c55e1e3dc890a9e0736146bf8f4d1e0543ae754860f21d5453624684c307ce1212a87d50f184a4532bc2c3a727955e0e1e2845f20d93d2648483af1e915e0639c862120f95dfe48587b72d095df6482880f1dd55dee04992f29c9f242404a8e4eade35bc432d5779a206441496a93270f3559ce24c8277074659ca797d1811dc23cd48ae8b0f1e5e2beaa48d23b29223a9aa12c6b90e6e5092a0dc4cb283539564628fc921b14a869508e54aeef0ef41a2839aaeeb3ce426694e2a98b0aec21d83d728c63dc47a294c4aee718847b65771a73a1fa41cb4dd185de3fd285bc28908b20f1425590b6a95f11847a294af028606a40a78dd121dd3b364348eccaedf15b4b29576d984a241c8b791712a524cbabb5d39d2d015da68358c6caecf49e47c356698396072475390bd007e59a2bb2c3312ce15d8e9938794ac735b6cb1c55f1918a57c2bb0c3a705ba52e2bafc16f1efd4a4e2659292ae4b241c1de9724aebb42ecaae8907162e0ef4b928b0ea8d70414a3552bb8c9a1e1c95d575b82f240a2915cb0f21765d3a7f4cdbf2abd437624f90dd1fd248aa810c8670eb64082bacc5bb219559d6b3a8658ae074c44b81557184ce55c2babd2d523fd55ae141956aad4f1ef4b5357559b16364ca1951db9fbe476a8a7d14f22953c3e787920aa4bf2a1c48289032572497ab87d70f19195d4e16184191dd145be8b78c25186145567999154aea323bcb97538f833a4e3aba7cb172ab95d368e283e710a95d2e7948f33150e162c5384f55898a3d528e9c73323a55d2691e9686ae8f024c87e4df1a72e3d446f89106ae8b364c6ca8d8f09125acaba1c20103f6069aba0c3d924ed5cfe13f828b12295cf60e0826904b15cee48588e72c914fde28f93f6a7af1df443793d6ae730b7cb814e379c42241439c92bd101e38da9bfc7630eb24dfa969c7390ad24b4ab9bcb6b1701588e4379622ae6b409ca9d57339f863ab2b98c7310e7e245ab97c77d2d015cb63078fa09f4f242c0ec8fa69dd7241439c8eeaa7af240c3fd851f2a3a47bc9eb572b8e521c0a8e6d1cd2c3d53de47394f6ae53154c74b56f98e0a5be2b93c0650356069a8bdcd3319de45eab92c907058a5142b91c8e71215588648287350ad25882b90c569101e3a52b8fcead240a1584371571d8e6a15a473c4fa7921612a47d3571b991a0dc464757199e8a0b0c76c5717a9622152b8ad4b11e215c4e48285eb10164332b88d6c912155c3eb3d8c8eae1b0c941959432a8cb051ca32570b829651f2b84c64128495c1e45588bb27a5422e225908aae0b48f4483570388764b3a94dc43b25355c060d98914a3bf20a47658fb923bd5bfe24f84892d415bf6484848f06ee441aad5cd332b555bee28f8656a21b0ac4886538b80924e2ab7cc72d1e0150a648291410ad250a2769c7871da54c8e0a09322adef0a4c9a156f58efa53ba875d1fd21d55bce8518f3cade3266c32a56ef88a61054774566f9b2659baa51c4c52945397636f8e5d0dad5bb60a581491f415bae26584cf29dd5ba61a291aeadcf0e9493156e5a472506ab71ceaf24714a3e28f928ea9d353a4b6c56e1a6962422b6fd39d0efa3fd448356dd808259a296cc1cd25b14ede35893b6a23b09c488e56db82ee50bab64c81d2d915b6631b926f24255b5e85f8eb72415) (ReplayFast.packedGroup 6 0x5b4abd5d4552f55531616f94c4aef34d9cbbc537fa6fe3aa2971d2e3120d509631d94249cab39544855491a73e5242bbbc4c72eed4e3e0cf938e9e3f3c7c48451d7a86e475a791cf232b894fc647593f09c4f18cc39587070e055a1e3be9686aee718c4bb9576b85de5daabc6c1cd2f195e1616e9784aeab3644baa56a78b325a9a991c1c3264550a61de9428adc31ec4b70533587b24cd27c7c16d1f1d3f969ce8fe4a1af435c48552a1a542240a872c86d11b21ffc87256b7a38a5ada711ce231c4d49364828a872572450abd4c5ed01c95b4e93786170cc14756473940f276d5f3634a8658ac035804136804b2f9a47545428f2922ba4604b6997a916be493435489050c661c2c98583a7120a1ce435484cb29aa5e84adb88c50ad21ee48a091f527063a54756858924de14749038529221617d4ac2530b9efe4c2c43788e72ee640aca1b524d97123bdcaaf97bb249a2d5c915816f25b25f04220927b2afe44eabe0c26d0d52241c8dc97c1135a4bfc86e81e70392424c95157c1920e1aa4be090dd1dca1b449514ee5920e21bc31b90b320764374338878f1dca1982b00d1d5120a5b4c39c86a9150a3ca48ae91812f522d7c57d9601249a45acaaf8f41171251dc319870b2aae41f446285690cce4e8c3649472af9b47545428f2922ba4604b6997a916be2414be6826d120e5b4c8ea8a851e5245748c097a916be2414a3792cd17123bdcaaf924d245605bcbde907b20024714acd500192120ebc04e90010d5222cc7b18f8b2679400680082bb093659a497d844b02920aec0fb938b29da0fe283dd321238a566abdec8e50efa5ef41eb907aaf7b4c8478891c52f795f3657d946f2c022e24be6559b903a5ef68428908aaff07940ce819aada75b4cabf97bd23aa2a147948905264251bcacd56d3aafe5ef426593209fd345a47f4557f8d5255fc26389072b3e2422abfd57f2da65ef448391d5120a112c43790dd21a6012c31b82dd074e24241a3834305764e7c184937505ba012c1d3844b12120aec184826d099e5b24b7f94951e8a02649a280e4a6eb50bc1c988e728da0c448159375286d55fe48497bd120e43741d3957f23aa2a14794915d23022becb0097b52f7a241c16e8905068e0d0cb81935f17123bdcaaf97bf2aae0a1cb6e93192d7155fe8ff84cf118a435a9afc86f0e16239ca3692430b2e1e3cb9694b0ae070b7426583d72e054dd67599374a68b371c88350d380960b741d391ff099e434cb648909093e4d149af809906ba112ca4a957ea1bb21bc31b82dd074e1ee48ff83970996131c26787b70f6a26a442a90b312121e3c3c094b128aa4374759860f1ed2500415d96970cca3a9c86181771c6a0c44abc559bab3609b4bad559b971245748c08afb2c025ed477b955f2f7e555c143817f1ecd5ef6be091d5150a3ca48ae9181120a2becb0097b51efe2e2477b955f2f7e555c1438f67281a05f487b4f7fa81e51b28ead1d5120e3dfcbde915d2302566c128900304861c2c35584c7077a5d2cbe889ad0c6e42ec95c9599281e4c945438a712f625574ac1925f25d25c94ab7949115f5560ebda97bf16aa45ac7a09583210242628ead1d51efe5ef48ae91810e165d2cbe889ad0c6e42ec95c8b5f2f525664a079325150e29c4bd8955d249a45ac7a0947b24be4ba4a578afa9eff5f445c48f7f2e965f44aed9237120e0e9cba591d522421ee4be896312b36131c43789ad238a387428b87812ba25024ba99083009609b4a4c81492569420e94d88c527a61b44be255db9d963ac4aed8f291e662a1c8088a70abb72e248ae91812bb658c41d3804b04da112ca4c814928d606348419660abb72becb0097b51dee557cbdf95572e4a09a498c94989eff2d7c7bf95db2f863b2a7bfd15d23025ea477b955f249a58049158afb02de3dfa95ad46b031a5982be2c6d31f414a6e36086bf1f414756acd838b1e915d2e16e8906a46f132cacdd59b2ec2241aacdd7d12b361df491b8afb2e965f44acd91c50c661aac4758829104e21bc9b291d50d02573c0bf82e525355d2e79796011e523cccba58a8714e24b3428f89ad1052209cbe292bca46f48dc35488eb0e1605bc1368829104e4ad48e9559bafa218dc4d68829104e1df4acd8f2f245645747948f332e96411454397c714e1566e355870b26ca474abe8d7d12b364c84b7593611e5e5ca40bf828f246e095c57d94072c024a3c99b5729a4564d84acd93211e6a457457d81792e513cbe7978b892f6a2d6477b955f29f25eea9b0d59b2fa222cc35588eb26c15baeacd93212fa222cc3d884c5099a5042acdd7d111660e9c31b89072b365d8416e91212dd6133c3dc877b235557d6aaf8ef69fd33fa477b53218c6e5f2abe8d7d10c664c8447597cb2bea13147a487b925f157d6be8863326425f2c48388eb12123d243dc92f907be0d34a2e95f4af9721bcbe555f585be5c0a990d3210d5657d426390af120e533c462944ca6435d8448357d184d25f449908f29150e5ca41d39261099618dca83526184ae095407c926107254c86be8932116be2e248ae91812f5a3bdcaaf924d2c023dfc57d57299e522a1c35482692e524b348758eb529120e2c7a4548984ae095407880f703ce48e402090f305f603927bfd22b04d23dfc147948924c25d74b5c57d18c725f4431c8b892a0e40bc0bc817f129a))) (q (q (ReplayFast.packedGroup 6 0x4aa2b0dc4bd2c3545f68be8908aecb5d94b384edd85ba3b7270fce1d1c3e38dab9cc3d72e71530645994c0a28745448a1511d89724472bedc5912fb54cf617a933ca5d345449745673887e59cab53c6af2d4d4c8e1ee9322a86b133ca1a57c3af86241a8a8cf3322a14896912955d12164cfca07946ca67f4894aae890b0d56239c99f85971212241ca6e84cb26964be2a6ec64111ce5374921867f1eda52c2affd5ff082150ee13496e6a4eb0d1c93a52fda5fa50ea912d55d12161aac4739225118a2424483890529da5e8cb3b83bd00da5d6cafd91c507ba5134ba4535da1763d62912d55d244a242c46286ab0ad21cd436e935d1212242c46288e70d560d24b1d97e527ea503c32886c3276d4d76376935d0c4624241d288e7120e47fc1248251049e5c9caae8909120e500c48588c50d5648949ae83a511ce1c2c320886f29d646fc8ea859b289a5ecc8ff8eb31ce6132c12882430a46542c9f28f4aae4f2424a018461074a242c8dc912d2e4e3e3c75380932e8e4bcc6de8eab057237d47ae91c52d415f96484890b118a239c35583492c764fd4a0786cb23bd4896482955d12120e9448588c50d56241c1de9403244a15b4bf2826d2c664e8cbef86ed2fd15f9648283bd244a15b4aae890b118a239c355870b0c8221bc9d195850c42199ca3986590d8e145cbf257e982925f9e95f9390afcb3ee49fa57c984d25b9cbe457e38d2a1962927cd0120c2338c8189269249d5576263955cabf71184afd555d920e567c4845655839a5952771cee32ab9400e2259002afc338a4aac5597a86e565a890d0bf0d364482affc8c92bfe3ba2bc1c4a705325e0ab7ecf4525ce0264b7e538f8ace1f0abefc46102de241403683bd2fbe5e8c0ab969b2d5a37b49c757dfaca615b435588c511ce1c3432597d92b0a4c9433f90b2ab030b74ac054c785d60bc4a63511d887212541d8911cafbb240c2ca864127ad5f6e31f9370ac8f1c3c48b5493a37a524a96fc86f25be591a7bbc81f1eed434e86995a4ad8f364c6c88d8b2d8e240a820ce2520815c0e54d860115314ef69de9703122d539e1f694e6afaf122cbeb9564a4ef131c93b56a9a47a5aa2becc64b2b31575660d95d4afaf122ca3f57d59c525492b7cc6ab2df15f4e5ba86f116e55f3e6ca8d9328e938a67148e2b28a538c67188e3328a55d766c58d8d28e9498648586ab24c1464e8c9829ea0cb3044ad390652b49580e35185610dd2580a9b1d34326c552261779658a4ef0f6493b50ebab12560abd6c7fb2ead541ea878c6ca8ef2c5ca3b526191ce5c42a67d2232b7146ae4398658aa5b123c1fc4e439c8654b299bd0a329b5531ebd18ea6a3a72424244844b05760e8488091d305ba518c7a294c700920c22b94ccfb19fa4ef441d91529b6724141de8db3247949de1a2848924ed4d8699382bb2d254346aac95a49b6736cc86856eb8c8221bc4738856af8f3044a595045868e5242afdd5fb2c49448689090bea55322cc954561b894e0f04b0d51d3857612246e157c3ab7a4b7295acc8d06f2323a9bacc1926e9526685d954ca9373204a4d5701991a323c787837906e25c02841d54d2b11448634e970ea46f3aeca3a5637920a3e640899636abb70bbca8554afa64a490a9bad4d526e951ee30b9472aef75dec753508189365282880c90905761224880525f961e45bc9999226aa1b0d141d095b0a5bb56b496e950cab074024a4f57b1969641eabe8c51d255d5d2e25384a31229400e15d8308ac5b5754ad3542390ee508c937962d1d595e9e22c97a6a94351fca50517d813a45f2aced7bb169636faaa8c86f2a2946de485838f236e5544ace575b842a08648685579898e566a72dd1171cb64e8a9d2c903274a155c88b53dd9ffe4bcc96a93dd120546c68d88908a4e71c2c93956dd8ac24e8abdfcc1b20c9375e482880f0b3e1cd4a1f4ddd9bba375aa99c1cb2a654d7e12e894d04b13b76230806d077a3b72a1dcea71e9a50eab81ccfb107633f2a3ad475120d5ed648587b525f14d168699508a92b106c0a8840aad9342ecad79548a95b087ca565375aa1a434e6128c2ca1cf3b644b690e6ad6352c4b5854ed920a0ef47f7538b87ba5d4ab09c2ef08ba584ab34d5e92a494cf60c292c4a44f42ecaa656038dba19e4b01572590ee5bea6c3c9071b12361c91e9724aa5f1244a97550ba73a490a799cf332aba542c9139154ab370a3c1294e0d9c1a5592b73c09d2dcd40067578f8b072d41eeac4949f2a6e5ef680497c0a3630e948d85557920a2a149789332a8ef557492d8f289dcb4e743be8396a1270e9496a9298a1bb202489dc7f70fe955fe0b795be9d3711647744e999d323a6c3cc5671ace20ce473a5353aabe5db2b38d67126a5447e88f87d90faa3ab2947c71b251d49ee8aa9548af832d7caa455858e661b5abd0c51f0ff61e5a9a0c40112c60ff2a63d4c728c64d02794cf292aba542c91395aea2df3bfc91555e395f642ecaf14fe9a2c63fa2afad0992b8a45a4bdd95f49dc73bfc771550d98925432ad2cc492b4954266249508a817502c8b754d5a81630ca997d32f22dd3d065bf8f40aa6f2dfca9b4ee19dc22d5a985cee116b145867709160a30346045ab55c5a3022d6284cd18122c14ba69749098a2974ba48a55151a5d22d52799cf3322a14576799915c9e533ca48a856d39c5e) (ReplayFast.packedGroup 6 0x3204aae97e4a13b2d7c5b3949f213a41eaa75d15d245540fe677903f29d537d66fa948b242e05bcadf51b990de40eaa45c9092916026448392172372500c907856925b2242c46286a91bea09b40b796b9271a1bb4a13520f920a0a3c9f4538d829244fc91c81f6a917241c90b948b0efa4b6448588c52c664e32a45d21725b2242c3548907118a522cb88920f27ca20a48e2890908c205bc8dc94032c665dec99c82c323663aac032938f25b2242c462939d27194e3ebc991cf0f0252c47dc8eb1271e3a9c8a08f8f02a63ed412281a6aef74b6448586a9118a483c484977b00ca126c783538daf26473abbdc909280646e41d2846104da05bc96c890b21ce5dec0d58045066a0ce46d680e501263a9c0a9813f081e069c9c684170892480abbdc9091f323aac783840f1bee46f40a987b92ef5483e2308d8d1b2a44b4376920f00da24142b493a2a41f05bc912920f27454f96a458907242e4b644859633118a435cbb99214a917242448392d9121637d490b816f099e239483991b903925632898cd0924424facb3b5643a0224c4c7655213921623147dc90d6acef33bc6708ff72ced485e90b87810ef64b6448589092426590c8e28e550f6e44c2836c3bb098241b290bd2132c864b6448591c5118a435c1eb87b70f6a485ab21c9071bea4b6448588e5099e24241d291ff06860d1c98c964329164f92b21cdf525b2242c26788e51212241c1d291ff068e590c9a5921327b623141ee942d120a15a4b65536399c63404affd26922b641a48ac9774a5af3424bd154898e36588a8b9d1772ab248c48b9518592162314b075173a30631b48c491732309583eb07890a9fdf45e491891831a125ecc8c48c6d29c645648308d01299a4fac9108c8d191e4ed43ee95772ab2309461652139bea484c7f782871ecd3b264608ec8a8033aacbe4c44328dd3fbe96c8909121623147f78829104e26b46fa92132f9235fc6c28eb1068e024c83b94b125e6241ca0084cb2c260bbca4496e125ae563495b890507760ed4aeb837924e1500643792d912162314bc98856af934b644858fef1212241ca0188292f923ee4757940d1d4d5f2696c890b1fde242443788c50d52209c9ed97c92d96159c83b56cb8d9a1b7433c86daa86341847879430af275e4c33f86812d96594a7f7c9091fde5004758913190de4b6448586a9118a5a8486b87b520ee5f227f7d4011bea133cb225033a17e3adc64693b506aa40caafcc86f296240eaa00d2d91216500447287b1118a435aa00c9092802133c483886f281a57e290ac7b70f6a52c490b53e588c2055c143886f2d0648f475393e50a4618dc34a9214a80321bc96c890b0d522314b5090d70f6e1ed483b97c8a5af099496b57938cfe4b4aafcd2d9121237d49a583a5242648f4a168393228257e480c56579d2a53a2a45c1d52915583e47287b121ad57e6482856912161aa4462942720ea4f6cafc86c70d86583a9fdc81d2e224fecb2b5211a46231b48c1955923125d7471494e31e1e48429c7c8c5271d484e909818125b2242c3d8890927b621bcbe453dba7b6242aa3dcc8122e657048bf9676acff59fcb87947b0d3e5e4abe4c6d12f914616a7193eb230950d68ac94e2a427484c483877b25b2242c3c09455273a05f40bd818102fe24247a683a5286a500498c8eb129623b2c7b4867f2165484e437818102fe4b644858ffb02fa05ec4848f4d074a241c8ff823f28064c6404992630ce2484ab1bd6371f3955168c39544a1635334680906122ee4f049188ce31e4a33c4858543f901e50fa92dd25b1e65516e6849060ad5b49c4b0950b79fc61b6ab07ce411c8a1952afcd5f9284d526ea4d94d8a8df0dbc1b98914adfb242415d83af2df95f56bea91a0ab2f21bcb6c52d99bea4b62706c44b1c194fd635588c50e6a15a497c93f50dba209c41486cb0d86565c32891deacdf3644b375225a366581475554dfab7247d420d94de9beb37d4912946f2c1d580e8e283d925f1583e48289072c1e11749128df507ae1ec44849603050e055c0bf911d216e5ab4a2d8fef036644c48a083b90ada4824aff545ba8b65d4c482806d2bf63e6475588c9094a3ba40d8933926c5580eb07886f244a37d446296030e165724a8b85a30b42568cbd58ecb29d21d8c7f957df98f25ecaa75d18329d55c9e8c497269ebb45e48d0917f2b7659dab07cdf50d564894475864110de5f2cae7902b10524d9434091c0a4b7496cba75701ae023adcb07528785da4a1aac2c6672b093b8e794925b1dc537d648584c71212242c1ec81cd29ad3ffe484809906f63ffabd1d1872f454616a669184a3ab48848ea5211a4224562a85d1591e7140c68188ff726d1583e6468c8f24160de41b8960eaf6745e4640923122ce47568c193eb29d74624a669727a9c646166809184a76f4884bf2d23127d659de8c194cd2f4746246808f39230b41848ac547ba17e4484a3d4e8f992a3a3a792cf25230953767928cf4a6d34da48c2533fa6d233d2aaecc87193545e66429178a2cf321464d5099a132459a8b0d16122cd45a684c91689c6f45848b45163a2c645a28c4cd332311456e699915aa2b334cc8ac50cb9dae432a7c1d2d5099e1f841ca4e179c2e3e0a96fc64325bd5e466c69790a2133604884527f9afe49fab38cd851db55b4e71996d2a9333ca4a4c52a98d52)) (q (ReplayFast.packedGroup 6 0x40245af8b671fee4b9448297f1184a3d048b5976d1e3232844848c65203a494463c91bf171233bca9b97c322f248c48c190e505ba3cfa872cc11183230b47938c6d190255749f5949b299a323464793b51a021f74a6c957724d2338cb3c91a12a4a5f4c79e525194de45745a5918129d636fc8b48b5320122d7c5b392e52fe23d048b589032eda319480e8909120a3c646508c25150a3fdc6848ce1161e42ec8df8b892a6e5f0c677948b18da453c8358c2d2a62306457d91bb18213ebe3599780a5cb4b941ec8903039a242463c8c6514de45745a5918129d636fc8b4900916be3ebc78c8a872e0645ac3be87fb09163fdc5a98b671a1233844838b0f28065434608932f203a42ec31b93f110de147c8e78b89184a49443ca8cef10fa21fca5990e5264e3fb49e191792ef62bec93d96032a924174a9b970f20d631bc8d191a124425704747917f26d253349274fafa5ca0f6448181cd09162d2c53794eb16a640245af8b671a123384483915d230236fc8b48ca1077a31e4437851f184a3ebc93d8f4122d65db48448c112966242463283452dd2599c80e91ff2eae5e7c25391cf295e1e541ce887f17124c9c9aa95371fda096460c9179050630b479692311c1631b40a596ed1902430c390955d0d224484bf6535587b2122ca0382612dda382a844c3bd07b20734245958705ba4224181830505fa11bc9aa8f8700d242427d7c907077a240c48494bf2cce52ba724c9030a3e21bc31b88e70d624fbc399871120564c9499591172a3e18847248faf2b714b967fb8b4b14de53ac5a9900916be2d9c48188c51a12241c8ae91811b7e2c3c97287b121764fc45c48fe92abe2424632849b1e321fec3be886f0a3e4c84612976d150e471480e925915f649ecaa4953720d65f0c6368f5d1212126cb188e5f18f2459c90592d89ebb30443ca932727863d7482ecb4b2a4a5f3cbae94751dce417292cc49b290646ec472877d077a1fec13381490f622314a01939f2a225b5486390d9238a496475195a328563abc17880690a3e3b2ca82858f1f1a159c8658e7903d64b2c11a928d2d85568e3be87fb0f6223942ca95172b9e568c3fa5259a38a4e7c46295b90dba188c2b3910924b23b2aad1c7090e263d5a972cff7169629bca758b5320122d7c5b389031a123384483915d230236fc8b48ca1077a4b9493d8f4122d624246328fb5273a0b74608932f184a4074a598cef295e2e24a9b8c19185a3fb479395a2ac0718dc38c868f2c454b9648383bd120624247da94bf273a52be47394af27dd3fb6ad692dd2f9e5d74773949ea97f126c7da948328060bc491c9570a013402448194bf20121ec447289030382241c1448fed0c6e1fec3be886f0a3e4c848e7902b281243fcb768f5323a23b2c7e4858f0ace44fc86593d70fea07bc16e92e4a97f3c644824fed85121ec447281c10292099c78c83bd1212126c7f69755282a0814a5f96031de24c6a804d0091f1e2422804cca12012240c6848ce1120e29bc8ae8b4b230253ac6df8b0f1fee24246329403228e242424d8c651fee328448181c1201234246708907169629bca758b5322ba46046df9169161e0a241de95951f6a5ac467783dd26460b7457d864f182242ec43790ff22aa45b4ac48c251fca5474a1394db27165db4a598c79203a45d4bf292212b5a30e4bae95dd061636448d35147920a2a149788c25228e126c0e08267290644f49cf81ff04bd451e57d90bb237e4ba48a38f231712536c79e95bd25ba3fa4bb6906b25b631b4677948aafe717ec7fc526791ce4fbc992973aa4f72c3c93d57f194de5fc44815727a2ee4f049189726a46f29bc8aa9557297e2bea7aed1a32aba3d7296ccc8125b1453e5a58a6f120655647938e31229e414c9d99236a0bb4ecc82e56b18936520cb4d8fb4aaaf29bcaab8902a377126c8dd55cf8c96218c43e95cea76f56b49db5669a17655dcb3452dbabd64d1485292daae131cdc47397090d76509498996b0aa932d2c53791552a92499c481509d969629bca758b5316be2d9c587909d12055c0e5a58a6f29d62d4c5b3915d230236fc48194db1e825c0c8a757f1920a2a14978914eaf7b536cbde8f40a4f72bec85d927a9e8749bc7a15545aada5512bf7c4cb030a4062b9ac18326455c9e6719726a13b4274999949f2e075c0cb9a52d999c24b62935d3eb19c245dc9e0917f24d55fb69f5949b99c23fdc9b48cef299a340463c949aafd73f2495156b984425a52933d2671c5a5ae29b1cce11fee4d8a7f9cecb1ca95eae9e0956d1fee5e8aad1cc6d29154d5e85f91211e87186476655d5a04e5c0c787516798f23194484922122ce32346478c8106ea31b4aea8f3d1e864d5ab65d74b22995c9ea6e8f259e4a5c9a818c3a11e060e441a19570aa8b33bcaa255e1905e5782bead179190248c4aae93eb26d24624a71915920c2340499f8ce3278259e4bea8f0e9e43099c7904f5d99c231946778f5ca4d7338467194dd24d641848ac90312ee94ebe0e093af2eba4f8ca194f8f868a4cd29c7c909068e393a8d9d17918ca522cbf28c6d24425564bae8f0eaef7520cab853e599425f927aecc791eb94b668bb92d8a84f42fcb6b951510e251fa9c6c56727454d5e79e96b926de5c8454357d3afa64d5ab5ccb4b1e7a5cd4af452d9a2fe5704b3b5217898e5952a45cc7922f2) (q (ReplayFast.packedGroup 6 0x131c0e0931325e234247fb8ce11e323284bef8c6d20d64cc439c8fc9150a0ef4991823f2eaa5194a3a9559185a306460882dd274e5c34b18908725c63fcc7c38ebd28121614b269005227d4c8e7cb8289077a500c612886f0c6e147c0e093231f4a3a9c91e96232dda4b14034869521e63e1cbb283012d2a3044b308c192f9e55a289fd26f0d0d56f6263890aa8b3126ca019458a23351fc88c824b047e193c80484cf213a240c989886f2b7a40ac0a48fc90ad23ebc7dc8ea9208644fc86581eca2334024a3f84cf213a240c98989070c6e21bc81584c72b7a442613381491f921ce42b48faf20fa23147548fb92086188c89f93a321b23ac48658909238a07b40f59403221248e411a8231247a4b1498d55bd920e29bc8ae8b4b230253ac4819009213a5c245c48fe928fe36fcaaf976d16a62d7c5b3927b2a6e3094ade92db15f64c4c31b84cf10de40ac7e48cef21761ce46848ff719c22c3c78c85691f5e23149168ca11d523ee4821913f2746131c25d84c12c9a432c72a890918ca514c8e28fed2fbe31b483595592a623cf46168b732602446460c822d182258c415d83a1210e5594be49106a8b3520c9cf4f23a0761e0472a509da8fe4274484849b1e46520ca3f8905120e500c25d84c1077a5164ad5954aa8b3240c483947f201224144848f232376133ca2c8ca10936520ca01939f077a131c31b8cef10de40ac6088267029231946848ff719c25c0c5c4824f295e4fbc89e947d273a4cac76b8eb30c423a9c96287330d62240ca5788c524ce1ee4bb892d51c9256e47169470a13b131c48555aba9225a6cad5570394de45745a5918129d636fc8b4916d150e24145af97032eda407461294b316a62d9c483909d229d3c8ea3f8f2318ca29bc8ae8b4b230253ac6df916921762d4c5878afb22aa5624bde916b28fe4024bb6901d121221bc481851f120a34247fb8ce1120e133c2639403097613041de94592a9207047cb92dd17121c4412182512dda4c8ca0a923d2b563a9a96ecca119de29bc8aa8c65184a2a1c4828b4b120643acade92dd2fbe31b4835933115362a64aea8119022e45dc918903f27d631e491055499206241ca3f9009120a516465089092806131c2678cef18ca29bc8ae8b4b230253ac6df916921762d4c5878afb22aa5624bde916b2eda40746848ff719c25524a548b889e47131c48555abaeca01a47c3554996be29bc8aa8c65184a2a1c4828b4b20f65524ade92dd20d656aaa54c8c510de18dc28f94af0e22499c358873304860944127939d0f025544b768fb928fa50547598621012a3a9cadc92c528e1453e8a78fed2b5551661de8909093621bc31b851f0ff60e341c2838b0efa4c847c491c528125954bd08795264e4f0c6e19458acab242424d8e5f2c620aec6e192e2a013132ca3fc90928fe4024483845912120f5cb2a82ef10de58cca0189030a3e52a424d86372c063c8c0e097351f6a40b48a083b50776588cb768ec90d264b940c2842926223d347ce809523fe378c8c54f23a952240c9898909120e5954a01900905de3ebc7dc8f23030606149888f4f1e9a3ac47da97ad1d5245049a64f2399c259546508a6f1696240ca5492f1161e241c8048909217658cc57d94a3150a3c8c8ae918129d636fc8a195572f7a46fc5c493311836535483590d322d245aca05934518f245e49188c2516be0bbc1eb8ff708b25ce48ee8433182210e482e8c6f190255749f593691f6a0ed48cc81cd068a377cb65547f92163b160e69006a5cb5bb40e0849b12064774219843928be4b94a0a8ed71d8a4f8a9a6d5f71d0a49b2b2ac909120652a478c890b068a5952a54c9072012242448294a929470bbc92754a9921252a4482890920120f5c483849b1206147ca518183030a0bbca0183bd1e9a21bc9889533279602541d0877d08524d34a3f94a124f2404aa54c90b068a5952a51d4a31206147c3fd89052012241c484973910de1df4bd08795250a500cb19951d92064fc480c9075120e0bbc47283bd0c6e1ec4462951d280e52a412a90d92472210c74488291d5e01a49c28ea91f1a4b2aa8ec8c50f62239443786371206147c3fd951d2aa259d42c9858f0fce3f4c7f9519999de33849f594cd23324d8aa2cd27928b23e1c161935aa9472414484900912060f5c24d89072946060c0c28f47250e4c44a99886f0efa10a421883bd28fe416ca50903700c65d9cbd054a39212402448193f1120a528c0e6851f0ff60f5c24d89072e720954a03863710de1df4a8e95512f421e5494296ed077a3ab49938eb927860fec1fe8f9924f2109c80954d999de33846378c812aba4faca668d0129b249a46719199a33259e29d6c3fd1bc64c9c9d68792a1134c9c76b9104a13b2d2c53794eb16a62d7c5b3909ca49f0ef47da4f3f873a0e6a816c1c1093640b487f9311012a42b40fd92e49d8b3b148a98faaa1cb434c91a548b877a3ed291ad235291549462c486b12c160e3a72ec6651cb93d560c181851ea95fc69d9902720a6418e75e9660a7fb241408793fca0bb2d2c53789032a4a41747188ebb2232418a84ed537213a49ea8a7cc19229d48de5c497c31fda41ec5b3923716bd453e6128c2d229d46ae7fc91ab122d4026804890b039a401c48452e583de42a4a0396eca01334246708907169629bca758b5322ba46046df91691206) (ReplayFast.packedGroup 6 0x49e494655e5abca5f5498a87c906f232349e08ce329ba4d8aaf2c1cd068a5b2aaa5c9092012552cbf195e520125034483890312123c64a99942d098e361c7538eaf263242746508c79252629bc8ae8b4b28fe30445c48f31093631947fb8ce1230221bca898f3315f656fc88486372055544e2638d872a664c6484e93b517123044612890716962d4c6df955f2eda52cc80e9513276a364c6c892931a120a3c5c484c119de460c8c494e322b2418468094cd27d64884ad68fed27622d9c5af81c102ae088405493af094a086aaf2d7e32012241c481890908c250340368f1925260ef4147849b2bca147c43791152ef257f48e294e1273a40eaa70c90710de4714a7092932322072c04a90ad1baa15b411f8e70a323361c98c85691ce157f624d93c309365284804890700da0ef41478d87281a118448193272bfa0fdc755814f23224e74178923d27be3d3491c80952f5a07bc6ea8dd9047e069a8c8c49b29420fdc804890700da0ef423095fd051e579443789030a3e3e646c3940d1f0e493c70084c10976483422891911e0a4f9c7a68ea724725a2404a81ef100a581c9d6554b92160f64ade954aaa670d1ca9957799212241c75582c31bda439c9ce82f1247a49e46fb8f4d012a5de288ac86f1206147c78c83bd051e133c84e942d2cce06040e583471f2e42b446292ff21fe3e0c2b693991f5647bc73d93f71cca3ff475691151cce161c2e985d51f7a3ee43e457e392125f8c15d9009120e2414036849b281a0a3c76e8d8705ba0e841de8f87271e598c7b982ff282d5f8e8048905051e5f8cb2a89092012242cb1488e7120e24141de8d8700da240c90795e52fba3dec320886f029640acaed824d04824e5498c55db920e01b41de95e50a3e1c44a068d871216126caed824f0486130425d81f328fa025491e8f872eca52a2aedd24f285a576c75891c523fa4c6a9cac09528f95796a06849b120e1184a2c95e4ac53240c48382ef07ae24141de84cb2c523ed2bf1d65512164024483890500da242424d846112060a3cbf193951b0e0ef49f4978f2bf608fc1259319012a375475582b91bda0e0c9c755fba012241c482828f281a4fa41de806d1212126c23095e52caa242c481900912125f8c9ca978f099e241448396530ada21bcafd91c51ce24e7481d55fb92064024484965512165f8c9ca978f0976241c48283bd281a3f1414793e900da126c23094a12bf637fc1c1923d1b664e3c04a83f703de4c6c6ec96049bff241c036846112063e1c6f694511bfe38047558409241a3aec0d384511bd246548cb8127067e17f496555e5a906489491e8dec9ce3471428f886f120e0ef4147806d08c2514420381a70c6e1a5485986590d0219fca038e712bca3dbabc7d40d120a241c1de828f00da493ca5f92912cce36cc0c0886f0a3e43fc7fd86710cb14e5648190091212595448597e3120a241c1de9629238a4c82b14c907120a01b4147849b08c221bc3fd877d27be5e8499393c32c51513e48191f1225e501cbe5944f27ad5f8e9498904a3fb0a3c0368461029e069c8fe97e2acab24144849009120e11841ec965512124024483890500da11849ca978f2c36242448297dd098e46dabc7d61b12120f648048905098e552ab14c9071b7258a2b0dc90907b22414804890708c2595448190091212586cbc7890708c224140369394af1f47944838905077a5e3ab2ac2dd07420ef41a29654a72b0a3c9ca578fafba0d1443789030e22190426397ad2866599c992978eac37241c482806d1212118414793952c36131ca06890926f20f6424d8e5f051e0734bc19265225e4064130817d26323d1c04a953326ce5004beb561b920a0a3c0e683d91212126c48384612c3621bc0e683d9120e24140368909093611843be87fb077a4f7cbd09327278652f42398f912c5152f6482828f07b2241cabc93e9030243fca5e931aac37586c1a29579098e3e04bd691ff030244bc87f93df073a3dd41308e0a9deb241c482806d1dea36e4b0a5395839a126c0a4974504ce05bc9ca9224ac5358a475554bd82963dd2beec9030e225f728f2c3d9120a402448184c923ca241c48284c92f060f6424d94bd11ca239c84e818128b20ef41a281cd23fe3e0c7c08fc525fe0e7428f886f0f2a37947059398a3cb552c47791b787b2241c1de8345236d552ea06828f2a964792705d3270296382a795cb4b15f63ccc5a98f2b1f7549961359264afc31edca914fbb969642ec83d545da8ba0d447dd50e5a1ca5f848d954e1a5220ef4b3392c0acd330446128907191a323c9da87dd2cd158b6b1690bb26615f4e6088c25120e2d2c8d28c8d191e4ed43ee90bb2aee5f4ca705433abb60e3a82ecc11217654c65428c25120e54c482e56b99b2636446c5849b2d7250cc0a593989e4f3094a9b925d1e4d552e0be9018af1f47bcbc7511996964462875c2672ebd4466ac497bcacc72424b3183431b8542762679290a10f0ef4ac054bd91ce23940e682dd2b3652f4a8051d5a46231e48ea5417ac623e64a0b9086a8ff46048b45009a01251fc481909d2b7a5c2448391191212126c8759459292e07fcaa550eba8fe40246128a6f22ba2d2c8c094eb1b7e240c84e95bd2e122e24aaf8c6516a6446485d8b0f15f6455487597c31fd25db480e89090936133c4378cef0c6e40ac48384c10976)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x53cc6328a6f22ba2d2ca3f8c1117123cc48c092f12a962a147718dbf2abe5db480e89091fee30946708afb1e5621bc97497c3276a5f8c804890712063c64650890929e6026ca0694032a963194267903d1afe0bc40be93e71f6a40647829141076a0eec143828100aa3a747df8f091a124c542b488c5221e5a8c1eb96130f9249c41bd8233225140f643789090136126c7a68ea7247242b481e92ff1b6e36f40a5932727ba21349cc53b5a76a132c2638d0919de5f7c6368f2722962d7c31b96b8a76b33846508c6514de45745a5947f18222e2479891812012240cbf192f12a962a147718dbf2abe5db480e94f3276a309479597c322ee48c457d92e9120e50344849403093631e491093eb2bee35fc178817d27ce3ed480c8f05076a0eec143828100aa2d7c7df8f092296443cb518f2718da544488483d72d594426684949aabef21bc4848f4d1d4e48e4bd68eb1215a40f48978db702964c9c9cc863d2bed46e648581cd2b7a401ab5cc1c12d71544604d823306ee44a2a79d0091212241c48197e32a9653ccabf94591e32544426784c7120e500ca06849b29063a9c91e93e71d5e5164b198199294247148dc877b221154462b494bf2a2251048a08f6f0cfa3f32a79cc25182229bc48197e325e2552c5428b891e5630646168c6522ba2d2c8c090091dc636fcaaf97c328fe3cc4bb6901d1fee338478c8ca129e63424af28c7922f248c4a0984c719de460cbd9918918da538caac91591c5250c2a09d4131212126c804890708c259dc0e58347012a5de4a568eab05860ae48738df722095de68048909120e59dc0e5912f280e42b42b68903068e5eb404a8eb12a965f8c78c94132ef2450463c95e529e632846128c65171229bc8ae8b4b23024bc45428ee31b7e557c79597c315f64ba4437851f28fe3044798976d203a2d7c462914b1e4e31b4640955d27d639bc83a8fcd1cb23f8c73994b12ac657dc7218fd29cdf2314804912f280e34244818f19194221bc28f849b1fee338480c818120564e6473d9563029639bc73981ef1de61b6c11883d92e4d396643789030a3e4d3472c8fb70b0e38e473f92deae4f482cb935677920e240c804954b2fc63c64a09977912da45046708ca118ca29bc8ae8b4b28fe30445c48f3123024bc45428ee31b7e557cbb6901d184a3cacbe18c7922f248c4af294f31a122bec974940d1212500c75393191d5e406483a828716be452c7938c6d190255749f596772fc6402448389031e32552ca09890928064c6480c90752ef2450499f927cacef4d347cd9676a69b4e0483e8ecb0d663f2490a934ca8275794a7997e32012241c4818f19194230946088a6f25e2552c5428b891e563064632915d169646047718dbf2abe5f0ca3f8f312eda40747fb8ce118f2504c2638cef1fdd504e4819009120e2424a06940300d63a9c856856d200a552ca0991411f9a41d40d09018a8272424804940d120e01ac48194032fc63a9c75890052bca53cc437966728263b2c81d55e5a9e63424bf19009120e240c78c8ca1184a31945c48a6f22ba2d2c8c092f12a962a147718dbf2abe3cacbe18afb25d22424a01947f18223cc4bb6901d0936338426795e518f245e4918977922823a740e590ad225e15b41358e6320ea0a1c5af9111229602e4793918f18da3204aae93eb201a240c7e69009120e1184906933f1c0241f4873888f2c214036a5083d92ced398e8048909120e500c2678c652fc6552c4818f19194253cc68495e52ef2450474e81cb225e0d1cbd680951d6231e46128c1114de4bc45428b891e563064616915d169646047718dbf2abe5f0c437947f1e625db480e94b31fee338480c81812732052c77983d919de4392779cf9909360ff498d9327295a3ebcafb4e9d99c229bc8ae8b4b28fe30445c48f312302402448192f1150a3b8c6df955f2eda40746128f2b2f8631e48bc9231099e2bec9749319203241d41438b5f0ad249f48a58f2718da3204aae93eb1d3a133c44996769d3b19f47b7533f8cfa4022bbcc90710de147ca0689092806126c2308fb52cce5de4178923d1d7636540a38f4d2472025485681ef2f5a47fc89794ad045e4f7c1ce9407222218dc99380b323de441482f8ea106f9579626794f31a125f8c8048907120630946088a6f25e2552c5428b891e5630646168c6522ba2d2c8c08ee31b7e557cbe1851f281a2424a01947f1e625db480e900500d63d3475392392f5a0254856912f0ada501c7d595e522823f3483a81a12031579626797ad11a6237478c8ca110de147c484849b18ca3fdc6708fb52cce0c349ef879718724c9c844955918da31e464091792aba48c49f593692bca0f648c48f3922b24184680933f19c64f04647920b1e1e1f6c74e81470bce3bcc73181ef0e5e1bbcbcb55e59e3232849e1920b293553cebf19009120e240c78c8ca1184a31945c48a6f22ba2d2c8c092f12a962a147718dbf2abe3cacbe18afb25d22424a3f8c111e625db480e849b1fee33841eb82ef0996584c0bf8fb52032477421c8c7922820ed41dd9075050e0a048bc94f324062d7c9188569118a49f48a590051e4e3cf46368c812aba4fac9b495e5120e0bbc1eb886f0a3e3e644278851201a21bc28f8f99120e11849938deb07ee4f7c75596071fb6053cbe690eea01b0ff49e1814b1d56195c1618fdb201a) (ReplayFast.packedGroup 6 0x36cc78c8ca125e23194bae8c2514de45745a5947f18222e247989171203a5034483940300ca363c75b84611fee33848c0886f240631e4974818128b205fc0be894b26322bec6848f4d247202548568f330ada2d4c6df955f296656b48bc923125824e748738ee5077a2a147958c19185a55646368c812aba4fac8bd8ddf191e526a772cc1119c23b94b3383a3098e130411f905919de42a4bef976518da2d7caa750e790de240c9788c11120e29bc87393391f0e45041de8f95150a3cac60c92c318da45ec6ef52c1920e2424974900928064c64758920310de240c6d992c126263b2a6efc9030a3e5eb487f8fab1cf63992974c903201246e4a068907240624246d98f1919424bc4632975d184a29bc8ae8b4b28fe30445c48f3122e24074a01849b1fee33848c096a91afe3ac40e59483068e42b457d92e90ada3ccc8a083bd1b7e2a14aaf8f2b18325f0c616955918da377c19e8e3d1a1245ec4818e3d10de147c80c97ad2c7e44bc83a91f9280e3f347398e589bbf30946328b8914de45745a591811212126c80489072372500ca0696a929062bec7998dbf2abe240c6d992f125d20ef45428f2b2f865d746088c19185a55646368c79190255744b683bb076a4504856856d068e072c9018f19194251fc7989171203a01942308ff719c2439c99c8f951bbe34248bd9009120e242463291b92eba3094537915d169651fc6088b891e6245c480e8db312063c64650940d0a3e21bca0196a91afe072c1a3849b29064ba48a083b5077625b48c08afb1e6636fcaaf92f1077a2a1479597c318f23064616955918da3204aae806508c2439c99c90ad0ada3e546ef8d091d62480c80c97ad2c7e44bc9489075280e1e04a588e73269938f6437851f099638f480c97ad225e41d48fc94070d6639cc83e517b898e45ea6efc3d70996584c8ee8ddf087249c4b65837924da323498a926aa5d34024483886f1206147ca0691b912124ba419e914b273a0bc491e879726c23d34727514ba5d246e4bae8c65184a30445c48a6f22ba2d2c8c08afb1e6636fcaaf94b32b5a2d4c483890920125034a0189031b663c647c18d0924063284a3f8f3122e2407485d8d8f1fee338494e8fb51d4e131c26084bb20b233bcbef8c6d2ab230b460c907b293e52d45b38f9716bd4ba66708903201224248dc8db31e323284632975d184a29bc8ae8b4b28fe30445c48f3122e24074a06890710de31e48c08afb1e6636fcaaf94b32b5a45e49188f831a12480c978806508c23fdc729939d05e248f475890ad2522131c1c18cef271e460c993918927be538c401915920c23404a6693eb2442580cae8887d10fe5c3a948c909120e500c91c9009281a3d348dc806519c23284632975d184a29bc8ae8b4b28fe30445c48f3122e240744818c7923022bec7998dbf2abe52ccad691792462362c75b929120325eb48ff963f1bbe2a1414893f707460e745af911125d24dbc8a580b901663c9c79e918d1e3a31b4a92965d224e32048d090ed2aba56ec0da97012935393e4028e4e9f070bbc2658fb4a4074024483886f1206147c48491b91b663c64a06940300ca3adc24d8461099e480c7c1818128b205f44a593191e9a48e487f8095215a5eb48ff92ff1f565bec73d86590ada0e740a58e6503de50acb33914107763e5499c90e7067a0ce4ac893e31c0e4222a15c86f0ce23fea7c1c4cf2012241c43789030a3e36cca068909280646e46c58461213a406483a828705023e0c8a083b512da4a7493e8f4d1d4e48e4a1597ad1d6242b497f9111280e02e4059918d1e3a597489394d9067a47e433e86b320f95366483806521ce43b499c964124da1ed483b4f83a3725d746328c2518222e24537915d1696460480489031b664bc4483909d150a3b8c6df955f296656b4a068909099e40641438b5f16a62d9c78c92031a123284a3f8f3122e2407475b8ff719c2599ca5f8fb515f60bc48a58f4d1e4e3e0c6368c7927ee32048bc936f2aba48c479e93eb2a4a4da4a6c5203899e21bca06940307ae0bbcb09963308524cf4428884f1f6a477421c90191e9a48e41da92032f5a4bfc9ef9399264e052cab34db398ca46e4bae8c2514de45745a5947f18222e247989171203a4024a06890700ca36342308ff719c246044818905150e0ef49499027051e3b8c7e28d0918f22d4c6df8dad2abe394ca598db3298e48f4ad690eb16be3ac48bc8afb1e562d9c8a5886f18323c9c6368c812aba513c68489091fee33848f28cef27c9513ea278ca127d655e40c0902b19de3fbc85884c72dae43fc9445579aaf233bcbef544f851e4a4c1c692910302513abd0c77d10de5e828dcc909201246e415d97e312160f641d0968b271e026c48382dd0576126c2308e5f262e3aacb8c814100d64bf2bf1c90923720aec48397e309364024230940d05ba500c1d0938f1ee63a9c035954b1b860d2418094f2aa9740244848907280650348dc82bb07424e3c753806b1ee60b7424d84611f32241c183830107f23b640a39614a9e7394c76c9141267249b29f2c4cf11ca4f92b8cc9072e323aaaadec7b1118a575a8dcc9092372242c1ec81cd2b7a535a8dcd1b92fc646fc4814f1b9b2a1a5478d51b9921246e448494f301364024bf1849b2a960524abf826729ca07ac0e78569118a08d49d1554bafc640244818f191942)) (q (ReplayFast.packedGroup 6 0x1ea4b3d8e8520694fce2b489030a3e1b74b158797100a4fca7d8d00720ee2394445889309923e3c4818fb123e241d4141829323d254ac4a481752b520f647c08f771212415424491af09463f849df8e2d0a36241c8ff979f073a462c433974b214e5a343ca84451d864c9c0c38404a77f3e3c83b9007112613247d891f120ea222c8f48f771d5a54ac4a495a91f024fdc481579fa49e48f4b62979e9fc35eb44834fb19f1e41dc8038893120a13247d895d912064c4c4a4889124663ebcaf88ea90dda3ad4245939f029207dc04a89089f6341dc2648fb09f57240c28f871b27ee3eaa844c90327be422494c5007921241dc2649006a0ab0e8c13790549eef158437493a2a6d740447d7936b1d5141de83b8906a44b0a3c8f85053a04e414c75e9224ab2f147c9fb9596a0ef41dc484834509863ddc2548fe09eef41dc4848f77120a3e3c9df94b71205396e48185570dd2396aa5bc2ef068a130c1de94b72cce1aa446296330a3e21bc9fb92af2db24814b6e4f779f1e4efc83b89030e721aa47d793cd2be14f5e31b93d6a79b4c4cb218fb9279a1b1c36196330c6e3dd29dfd3bf12113f0648185531f8141de484927720ee131c48483451f1e240c35488c51eee557483b8f8f098e24241a295d90c6e512c4828f812dea3e3c83b955d098e576431b944b120a47c4141890312120d14bd68f81077a1aa4acc848907b2121425184a7280623148fa95b72652225ca77939f1d625b1476585152f3e164ca1c8ed325421fd47569005100e2034942887110c65b0c91181152ae64e8aa77d55d2a555bd6437903a9eef1c6c28f863710de5b4cb1195512c9624147c097ad239e4fdc33286692e3d3eae75685571f55592e39c944aaf3f0ef41ec84c7068a12248ff979f073a462c8538915088a5b0c0de964aa8971aa448193292022590c98997812be252c48598fb90dd61b94a2b887f279a454c91186c30d963b04a259204a0ef131c4848345091256cab8bce2310de5c5aacccf8f2b32242426390771eee5bd4a77965f0f02493ca2a890924ee3e3c481890520225e04a585077ab323e3c459881d279a1ed43db9076ab33131c8038908aabb24244818f8f2aba192c98e8905077a1c341a295cb2b32131c9929432aabb24249dfc4c7200d3e3e2638f8ea347468c9df5593ab26557283fcc7922f13e3e4848f8f1212241c8038903201241fc88c86b111ce20741a288672ea2192cb4087332ed6493ca8197ad2cce24143819141285215a4b2885b5118a4ac47fe5119a0fe4464481890705de0f9c1a2914d1192401c39992d1086e49440bc9673068a55ac79f96caa4a324142b493131e323ebc7dc9250a4a71bc4929565b8d1a1864319965aa0ff242488c907f28b2241a83fcfb12231479e482880f23cd446626389092232401ab52d0bf0f525c3a958c75d25621e4aa55c14b2185470e7e48fb92c99417657d905c9ca711648718e5326720b1480291c326224744a555119a232402448196a522324024481907f09864464804929302fe240c388938f120d41fe48283df098641fc7b1890510ee147c3fd877d259a24248f094192bc23f247c58ea92dd220dc41995230ac623247d08fdd0fca229a83fc9071212130c1ef96e9068a05fcb0982ef086a10e483f91bf2a325d2ab52d6a5120a5c24a2e96a5120a5c24263851f0c6e241c39c912f2d52501c83e866726095a967aa89070c6e5a9448488c52ead5a9626388770a3e0a2487f8fa1106e50341a289089eab20749905119920e402448191190c723d5426396a519423a1c4818f552012241c88c84c70a3e3d8c17793131212500c9888f9b1d625212743d70912122e2463c88c51f1e2d7cbab8e86a90b408475456a59206402488c86392d493d5688c86392012241c4818905098e5a947aa88c512123e3cbabc4c7103a0ef443b851f068a493cb33940d2eae597c42c9285106e224c861926f0cd239727aac2ef1ea95a9640e851f0ff6242478688e5264240841a2883710664d44b5290c3290a19b48e88fc8a233131c88c84a92012240c28f8907293a241498984c70e723d8c7dc85692d52241c4818f1908de232480488770a3e18dc8a284c72be23eccbab8fab2aa2399473387c71fb2508a88cc90907b25ba2743ccef14de2bec5878a852176240c48292f11d0e2d2c7998b5322ba46046df91552232304460c94d52bd24194ad3953118de3204aae947f22da4cbc9a2917927d63b546848c6523425f4cb3c9544ad532414989881d11263f24bb58f9b20415276483900912065274263938f90ee240c28f8fa1106e4e3ca068345121150367c0975723c15276a03871129394e3e48193f10ff621dc28f8255280e3e8441b8f0ca8bb122c263945d2e814ede6708ff728a64eda9e3cf4d07420e6ab03d75d2c0e4f1ab20c6bb0f6e43626d9c1ff0416505283dcb4b14de2bec7998b53217641ea79fc3b71e7d46e616e91b8ab033d34ac051b9a8063c0c7535009a012241c23091b900ca36cc195964112120aec1d0938f26325034b545641920e0b1416d8ed89b6736cc4858909068a485e90b890a9b6736cc80491b912062424483940308c25034b209459049a090498c8f7b012a5c2ab20c51f0e2221bc320964100ca126cb5481cb290602548568f7b0cb215b40a581ef2e861ac446295849b67240c80489092372) (ReplayFast.packedGroup 6 0x4c4c31b8fb9225e501c9cc9623106a19c482097eaa42b3d8c90a8f24af4733bc481907f18ca34249788b4b14de58b47fb8c6d2b2632049f58ed52f465eacb3491a2a387470c75453bd920a4ef4b9490772e255166a2c817904ce132c12a5459a3e2401c485900928b21df44728f10ac0f5f3cb035459920e3c848f89009200e242c4849459077a5264a5f541592163c443c0881d1e4a547c7dc5499899e3c443c0877b2931516648491f104ce4024803890b120624140a4947d28065164a0a8dc1012a09746f097e1292207e40fe969b05164b1481494c31f3212ec15c82c308165d9422b9550afc3099c0a4947d1dae126c7d797e12e2a133cbbd5551a8de43c2792c86712162074788877b1e455e8eab697a3099e3c92a4cd009121620747e48e552d421edc7dc8ecf106a547a790c4cb1e4147c648391f112065264aa8871b27ad5546803890b23e2240caa88f19292e2422769cf19120a0ef475785150c9a3b4c80291d901563eac4845499a00e47c448185930b1e52644858ec71206147c38d87fb11ca1df476592972c065e84acb960f10fa155c7cf8e9f222d526648191f12aa2162c4849497920a500ca4b5551920e401c8f88e61921623143548f7712061fec3be95972c664fdabf9c90b1d96461272dcec71206147c38d86a90ff61df4acb86370aae396ca449117117a230cbf953f78efa240c3fd871b0a3e18dc43793f71f825b4c2c98e609f83240c3fd871b0a3e4c847e08ecaa3e3241c803890b23e23fdc677881d19c226b48e28ca117123044537915d1206590c4828a87077a5544a4c955123e2240c803890b2c8624144849403292d526657d95e30e36147c85d863710de571494186591eea45a4484869502963cc4a018f831a1231e46129499120a0a242308fd72ade055cb415499961e4554a4c90972abe4cbc632901d24225fc47ac5551a3e2240c803890b2c8624141de8ff719de207467089ad19422e246088a6f22ba2d7c85186a9118a42647bb890918ca3cc47c18d092aa247c448190071216590c48283bd12123e0c6848b8918222d7c537915d214642647988c650d5223147bb8a871fee33bc40e8ce1135a4714650871b0a3e18dc43796d3184a514c8b8901d18f24edc48283bd241e3f14912975f097613040c981972c6d4edea7595c52f76557ca5992112b5a4e4c83f925f24622a6c54c93b32baa409c24d8119022e4884a5093b727d63824260903eaaa32becaf1871b217618dcae292832aa23dd461297bb28a642fc8b8955f203a52cc8b98c2d18324e4caa691550d922c3cbb793a2a3e3401c8f884cf09964ca2a4bc289292e3e5c9cf521198ca30649ba8c2d20fe4844bef51ef92161aa446285690e72484cb5086470c4259acb6cc6c70dc54ca648588c521ae1edc82651f1920e240c8f8851f0e36401c48593292c06388c31b886f2506522448486932db2528c4829011262652c47dc91ef10023e7c74c90d729d23ff446e85570abe3f0c8a986f922255b668f890071216309468489030e3618dc7ba814b29121a54941886f0a3e4abc4848b89182229bc8ae95e32b8a45a479890bb15f65b649ea8ce119423fdc94d8905150e54841de8b0f2cce45548e7954d0cd2199484b8cef2abe4cbc63c92db20c71aa47ac88c52e3e4ecc8139062a5b73044a5992db1822439294dc90b120618dca4486930e364a0c437851f1c46580c9949011262652c4afc8fb923de23744008f9f211e4a6c86f51f1adb22424a0191f104ce54fcab850e5a966319460c937521c95b66803890b12125b64b198c791a12401c48586a9118a3ddcaec91e928a62e246088b5f14de457485190991e6231949ea8ce11942240c7fb928f120a2a1c91294eb2b8a5eecaaf932f203a3094a598cef2b5a48d48bc95592fca30b49108c192baa3f82b6cd7731206147c35488c51eee4ca431b886f29125b6434994cf2946241439c95f11d824f3446e9222a99f240c31b94890d264ca435488c51eee533c35488c51eee240c28f886f2db218dcb0193290e361ce4af8964b1d821bac46e91aaa99f24141de96672b2e473c400887f0cd21994a674fe1a4be4e4a947d0071216240c35493131f5e57c47dc86cd27b54136bb995f8aa432414b299521015605eca168908a6c733bc7fb918326c54f5680393d5121622cc26784cb2d421abc82653d5920e401c48193d5251e2424a018fe112924e7ca9f91f09fc3401c48193d5251e099c814553f8292126c82880952a7d413648588b32d421ab4b8a53d590ce242c994928f11661aa446293d527b64134aec8f770f721edc7dc88dd2b6e52c428a8fe1250a1e543cb8ead10621e943d4962b1c9639349d187bf299658227d5d40329215cbe472972ea2e756b48b950e5985a439283bd0212085401e803907711ce132448483d929ad401e8039277121147be43789030e3647bc7d54e619cc2391c7565007a00e41dc91984c91f020d144845007a00e240c83b84c912120d14bd68906a00f401c83b8fb112063e3c44588931eee565a919cfb110de240c28f8f8f0e3641dc803888b112624142b492331cfe42da919c9031f1e401c83b8fb1112224149198909091223941a28e23296221bc46e93291116224c26493f30e5e42244028e91a3fe241a74cce991d2240d2844d4b110de240c28f871b27be1e5c8448fab2ac6))) (q (q (ReplayFast.packedGroup 6 0x51547544e5ba14e0c8a771cee329d558d616f9634af0307047905007a00e241ab69c51f0e3621bc31b96d2a00f401cbc0824f2f02396c6848c652cd6401c0e78c1114de45744818b8912b2242c2679093161e53acae291691e625c446708cef1fee4fdc80381c11cc14fde57d851f0e3621bc85d86372da64fdc8aa92af184a3284aa690bf212e557c99794b3203a3da44859393118a30647bb8c2d25313da60e090069d5321bc31b902b0e364044b218ea91ed25582730cc791cb65e048038959099e59ac0e79711120647bc4828e61194231945c48c1114de457484994eb2b8a45a4798959d2abe4cbc80e8a871fee33bc6708d0926523094aea8fe124214ca6bc0900712b259ac48584cf1cb6073cb888ce1120647bc4828e61265247146508c6517123044537915d212653acae291691e625674aaf932f203a2a1c4628f771212500c7fb8cef0496342428f871b10de18dcb698c2528a652cc8b98c2d18324e4c92f93b3204e07a40e481cb2472528491e806921e5424e80381c12f02401c4ac890b1cb659ac48190932f02401c4ac890b099e092c1228b891cb63424632966b039e3044537915d12065c44462846119c23ddc7fb91ef120a2a1c907965300da3984abb856d2746328484c86ed0dce407489690532dae3b8cae2959d2abe41fcad68c25296541fe83f8cef23a9424e7118637291219ac3388667239e4e04a5851ef92164c4cb2191eea1332d7c8ae90a321323cc46129170a533514c8b95781a00e0734bc05763ad863e6443897632af9407e91e924eaf03401c0e08909200e5e04730924f05e20bac91c4e619cc259aabc0c90b2cd6240c80381cf120a4c4cbc087391f7257c436693da9cb7396c0e69006a1e706648794e5ba00e242472d81c109960bbc9278905121659ac80381cf120623142b4873925a64e8cb1986eb0dca147c38d886f1f42407c362927d2532424c8a088131016200c1cb91ab06924a5272dc9091cb6240cb35900703ae255c26587fb05de242c3be8f19120a0ef4b1994032b2e48ec988851f0e36155c03493a51f51396e485966b2c66396ab97c81d2e5d59ae8049007039e073448588c52cd61ec4b2d4f0d92163c3486c566b920e401c0e6890b118a40240e7881d2cd65f7426784cb21b25a843da87b71d9e20d4a0a566ba012219c80381cd121620740e481cb247a070446281cf1206241439c93130ad23ebc9168fb921b2133c484966b0b0a410c7da94b10eb6455c8a096930ec647c2beec1c9039648f49278908acd724142b4873912162314b058fb4acb7242c472881d21b147c691792071d59401e80391f12cb6242c48186ab0e1a239c32597d90b224c9490996a10da659aa7b4c51f10de3da430786650cc1596eb2d9007121640248f888e72429596e8f8965b120e58ccbee547ba2ea51eab2dd65b120d5dce4859773242558be7879220acb7596c17783bd2c5e2422b2dd65b120647c44829009200e4c74485562f89963ed2b2dc9071212132cb2d82ef249d596e4838903200e242c8f887112cb624142c487372b86242426582ef1f6a58bc75688e7262650948ed8fb90ef61d8c8ab51f1a3e24024a5a900712163d54803890b296a47c4a2c890325264d42786c9ab21a94d4648382ef0996242c3d889030ff6402443b851f11ca1df440e8f192f424d4478689090c6e580c8da9285120a21fc99383bd27da54747b194111ca622a4ae353ed86864fb2949d2931e3224128dac803236952d6a5a890728fe132ca518908a8ff47c4804900728fe133c90ac90b103a4852a3fcc7917123044537915d23e22d2ca3f8f312302516457d8f331b7e557c9978903200e4024632901d1212242c40e8d09184a52cca5a8907077a23146508b5310ee147c92796672ed6241ca5a890323e24024a2c8909249e0bc4147959b21fe05ec31c97251e9a20dca06576b961e42ecb0186372ed6411c43e914522aa5624bd892371fca412c67788dd183241fcb878c2d24424fac76a97ab190231b4aac8f2718725d74714932d28a649ec18588a90de63ae45af911f28f256540aa83dd081d52d66778c1123e251645c4890315f629bca5a8a8520f63064897915d169646047998dbf2abe5354a3f8f31265e4d1448292f10ad2401c48588c51942402443b851f18ca4dd483f8f6321761ce498996030c6e3ee48a28c792042237442788d3108a4ef474c901b0eb6455cb4993392d4a48849f58ed5230658b44838459099640240bf83d72c260fd480c81a3081d58b6587962d266241746368b5f190233bc6128907121630443ad91572d264ce473b96a51d5a4f0475c956d1a02456cbba915920d233fc6788ce5234a0f5c8d08e9b2a4a5d747cc501b920a1ce482191c3203540864858f631f7218dc40e851f2822395445490210ef64a5ca2b887f22a541764818afb14de52d4542907b182245745a591811e6636fcaaf8c6526ea24149788c192c5a31b4ac994d528fe3cc4997934520fe4fac76a8cef20ba468c8d0956d2fa63fdc8c38d0119ca57fa897d1f128b22e244818afb14de52d4542907b182245745a591811e6636fcaaf9007201231949ba8c1929aa51fc798932f268a2414650890b18f244bc5878f6326263ee479284cf2f4544be8f89009200e242c40e912f099e4852897d1f128b2240c80390091216207448288771ec6) (ReplayFast.packedGroup 6 0x5f1278dc8c921ad38de9858e36a4b7496c9855477a8ee4c2a6c6c1471b2236347cc8f1aa107420cac197c12a6d401e8039592aab35564ac98c811e293bae7758904a30748c48c15507a4624faca1a57bfaf7e541aa1ad4cd26d24624a2d9434a30748848c193eb23125334a2d950aa00f3194aa05635921258d4803900909860b947718f03120e4de4b9c4ee39dc64dcc4828f1912054026b1a83d9200e241cb1a84c712120d141d08ee326e6241448187392012401c4849635120e131c1a283a123fe5cbc7715009a012474c24491012e821aa4916871b0c6e21bca8a8ea12b7a3a42a73d39f29cd551e9028ead0c3e1b8a855d0ab2a8e3ce27d3c905101e12241ec8fa7039a241439c85692b665b441a492d30c3e4a92a84cc792a113b8eb1a89091dc63b12bded0832f793b8e2639634a2bb457477195c522d245448b6955f265e40749ae93749e3736346c88f1a9c37386c70c8e16a0db117c145906cace335fcb38525ba2ba496ca755477a2de3bfca3b545b9a02516aaa3cd092a8d46266849188a15734248555509aa1245e280ed01d22f157aeaf59174a2a3454484b554daa9a425aa87d50f2b495d8ea878c6eaab355646374e0d9c1a5d8a9fad3f512153fce7f9890aafd75fac48550018f724002bc8cd952f214276473909cac835904485550d898e54326c5cd8b2cdd50fea1f8904a49b49344828a872572454286dc8e121b5415625d9054aab70754aad4ec990263b229b9d373121258d4803950d120d3d4e2c98f52a6e7131cb1a50db90fe436ab17d62f27d53d4e2898f5326e54dc62c99370afb31c3499297d8ac6b242cb1a88e72b0e4024b1a9007215e241cbbf83bd12164e9cb42577fab0e4024b1a8903120a242cb42977f0f6a4732ac3d6352b0e240ab83d7071215561e48588e70e1a5f642c893252ee558d6b1a8906a42b3094be15739a6225ce2b1ac90b2c6a133c8038909242a402447282dd0742493c48287392b0e4f6c978900705ba493ca0189030896530409f8f031f6a46e49cf914124fd4bc631b900912061c6c3698f74ab0f133c3dc8390a42b24244859635099e401c1d0921511ca561a90acb8914de457490a8b4b23022a14481890525e23b8c6df955f1fd215a4484900707420b74632890b118a58d42678cef11a623744728ca118f240c457d8f2b2816407439c90bb0c6e3094be1917907223c0c7da87b9068645043e48e9524fa14a49ab922127d63b54af48637263219bc33e90191d9a0a1c73555e9961e57a48358c6d19025eac68493112e713b4639c87b91f720e5c2958ed0a06358d448588e5120a242480383a105ba133c481873907223c0c7da9031068645040e4939f247249fe93e900524fd485648588b31212401c1d082dd2c6a133c47293db0f720e42775c52b1dd558d680389092c6a485448383bd259e0b7448593a72c624fe41449009171221bc8229007120658cca7f8fc10b263b4a822d045194231e431b902b1d5247147914ea99206242c804863729121a547548a870a3e21bc957871b250642fc7d0814b217629bc8ae8afb1e6657148b48e231a123094803890905763fdc6708c6519de578caaf916b2eda40748ba923123064624a71915920c23404a6693eb24425f0c88b86710cca19a45879062a22f473ca58878d0aa6445c9fe8f9909364f42822c86f0efa18dc82252cf87ae0b74265843b259e06149e350459206147c38d8fc1239e3d4c8e854ffa80653fc8229086abc729bc8ae95e32b8a2bec31b89030e36401c84b91512766126c72f94a1213621c477e53f9a00e242c4849635242a231480486a9120e0b741de93a721ae47149fc949327b6240c31b886f0da64bb29fcc90b2c6a485446290090d52401c48382dd077a4e9c86b8829104e471448491bd12064df4ac793f91fe63b3c8038909120e0ef475793c71a1231948528c25171229bc8ae890b20120aec481937d2bea241c16e83bd274e58c4462828f2f265144945933928c65e5477a55f5a9d657d48b8901d2b8a5674aaf8b0f05ba58c45af8ff719c20e84677871b21764dcc9b58513200a149c54393d11f0e3c3c7cc83272766370c6dc8c792666489c1c5924127265324be18afb28f6579cbb453c785ba132cb9c8183278d524ea7f844b05760b741de93a72926560290ad2152c6a401c48484cb0742241cad8937f068e4c44b9c5635ac6a47bc90a9008ac6b240c8f796351212241cbc0900922ca50448a08f82a823242c7b189050ad21ce446288690c6e2074764927d0a5214ac7dc8e5528223c349368e950f9222b436a8e8b1ef221f47f3929f1d9a5e5c30c9732ac6b47bc80492151216231480389071212459448191ef201258d480791411f05403e4348637120a15a439c890b118a3ebc40e927d0a5214ac7dc8e5524da3a543e48e8b1ef23f9c33d8ecd1cd739ac8075635899658d479092ef0f725ada8b2c90323de40248b289051216203c764858b0f62207439c85691c3e504472a90cd2e2622a471287850bd24c3c80b5165a3de40248b2890312165e0431b89050b16203c3d888c50e725c84ae191e71e863e8a9bfc2b327d94596482890b101e3b24481858b0f6220747d788c50e7215a470f94111e1a4334b8988a9039e1ad48b285e926fe1fd49878ffd1fb640ec790951aa3df240c8f789049d5318dc43793132056)) (q (ReplayFast.packedGroup 6 0x1aac32588e51d921cdcb7c859f1e024374b235639a806556cb19906d20aa0e94136942f2db658e4327939f1e9a48ec482979d233a024c12c9665291a08440fd93091b4a083c87c939b031e062492b90ef2be63aaca04953ca8d3309467794b328d14a0ea4396c709125b0aa6bc4772b51511ea2390faa8d356b48c1d61d23055ddebbb946907b20734a6b8908a8d35ddc0e69468aeef242ca3486a9120e5ddc34692ad0a2e148c9418637247e5b4c939861f0dce3aec71988c52dc2241472b93db1212373c36783a521f636c491e942d2dfa5fcc0c28567248a4e8aa34d7770c6e48fc939825920ea1aa430f86e71c6651a4adc55b78d521b9c75d95b71c66231483a890527460ef485a524590de18dc3be88e52642473c81591c51d965024a2a9753269249129d0d3a1292a47148055777aeee2422956c86f25595ddebbb90a318f2241c6fa8b0f15f63cd49158e37261618dc85d83a510de5f4485f93fb1942567c9a591ff12164f6c1a386a9118a31944598c2519c23f9448393fb2b3e242c9a593db2eee37d446286a9074a21bc5878afb1e6a48ac31b873929d25b7c8e7913b29f24b4caf886650d8e1b0c32e54e992163b249ed88b319c2309445588af18ca328443797d1217e31e471b930b0c6e42ec57d8a852b5e5534a74914110163ed4b338ff905ba473c89d9489182221f45c48a712976557c7ac915d1ebd53a6542890b1d9215a439c93db1166338461288ab115e319446286a910de5f4485f90a318f218dc85d8afb0f923a5495294e92b6a5c7c3e88e690c423fe433d9489239e29c43bd9143286e536c5c4916b2eda527cb0e8f5e9fcb24145439761249e50b4ad78c111fca55348b6979916be3ddcac1945329b645c4a59961d22615e661ee8905077a53b4bcc938b2c4a469c189975aa7f737d443797d1217e5ddc67790a318f2241c5878afb1e6a48ac71b930b0c6e42ec9fd8345224a241454392b92d5e5434ad79201182255348b68ff724ee0f6424494d716be5b4486786a926425cbc81595831eee20a46128ce129b6514cacb91c12eda52ccaf58a711712574c7ac95e724ba543cbb195592442320476a94cd26d2516c8558cff24aa3a3c63291a0a24b4fec3be886f120e18dc89287b10fd63e9cba696af2402535a892d3fb068a21bc93b83d909124494b9094e91eee073cae653fb8efa37d443797d1217e5ddc8518c79120e2c3c57d8f3524564c2c31b90bb121646149fd86a9118a5b84472902b239e31948e2882919c24a8cb538c25281247044828a8717123cbc95c95af2a9a557cbb6961d2f8a24141de940320da53b4bcc92752d225d4c7cc8eab2c4a3ba40a8820d2eb6086410384a525d601a418993c904e25bf49a18dcb1c064722be2cb5f1eee5f14a9a9453293e5f0caa192212a824b5abbbc9092eee3b147fa4fa78fda3e9abbbc909120e5b844628ff505de18dc1d2959f2eee436cb2b8ec72c5624127fac86f2fa2241c177890b118a5b8448483a51fea241c484890b2dc21aa495188b3280633841d293ed182231944628df510de5f4485f82ef19de428c63c8afb1e6a48ac85d8b0f230a239441388292d4e47044828a8717123cbca33900325724f2caaf940b26ea0d1cb0e9221262245fcb488f772f8a514cbdf8c812b8253349b18e8f23423094a924ff59fea0e4c48291410e7215a474a9205038237ea9f6c3a712161aa4b70890925460aec9f6849f116653146e183472e7144c691895ad22613d7e91897c3226144ee7bf88e72485380e70190ee9c4f242c76388e50d564d94b838e271eae44ec48b573192120e944148ec710de239431b92cd1e324accb53945521ba477c45d89171ff25cc47af8ed70cba196436285231d7e17dc87a4dfb85de52948368dfb2ce20d0c98883d7223a47747f58915094a41b490483d71c36495c74d8155267a3d327f5c2651fd5386e48a822706ee386ab2bd27712115a9e437880f259a3b2cb5385652cad4b5e8bf8c812b8233bc6708ff725ad4706399936523814b5ea6692d6a2b345647fb945aad230a24b489449205138ce46286a90ad238ca7e7d22f1f9d3d8621d82bb1ec23dc2801cb89293e400cac154679e6a5d3ca334ddb81d20392b7ecf4d2cb15856a238f5aaa0f159c7655007ac3a4dd4a84d231244254227d6cfad16bd54269f5943599de3fdca1a5593ab5a564a868d0d12a12401ca8353fb91ca4fea74dd2571d360544b0a4d918b523e82801d02f16bd3d1602583af1e8a400c6c880992dfa046c0724f458576400c7a28145033606e46ed952d25cd481635492052be15b2657d96c89ddf024c77780e701c9577eaef8f64a8cf4c2cbdd954d205e519aa30c61728c146aead790829f5b09a40e08f5b2f223d42715c14b1f41564ea8495412b2558969d09624ab27564ca8355d395f642ec5c48b0f16be579c608952528a6574c7b554df820e0414b614e31920e38a471895dd28a64814a6f5333a9d62c3c9998e2fa17654d2bbec9052efa3ebc9594e339c6638bc71587392a8d4ad64629720ac2f1474b0b4eed8e723bb2b8dd71b256a5b5c48a84451f595bceb7997beab2f1df43fd9596ac571aa47bb87390ad2203caf897211f9e1b94375962b24de14a428e910b0be63bec8d589931dbd560e8b78b0f15f642ecad79534af8b2c3c57d90bb16be579c538851f0e36) (ReplayFast.packedGroup 6 0x55348b696f9098e132c612886f099e3c446708c792abe5db4ac98f592e3e29c42d79078a7b751b448292b9150e37d457d8f35245621bcbe896f90996133c263890b205642ec8528c111e22338463c8b0f1d8e32849ed8b8904863e24711932b27dd4f6e71b930b15f656bcaa6916d184a21bcaaf976d27b6564a7c4c909074a027487c4ec7982237d45878afb1e6a48ac71b930b217656bcaa6916d25725be426584cf098e242c437902b184a31947888ce118f21df476397cb1f1220a443e887f1c4e59fc5c4955f2c025db480e922122fe50d4ae08c812de61c6cacb8f532b1e3b2ca2a964cade74ae448483a518ca37d45878a711eb24974aa096f32f9e3eb479b546dadf2132c263890b099e24241d2946d0f6e3d14826546dadf2131c4858909074a133c4628f4521ad3dfe4378f7f28da1c2ca1b860f1eda51cc3328ff09e8b09a404e964321f1564ea598c651fee33bcbe19592a14b241c48496f9099e131c2658f112806130425d82bb05ba4294136844b1e8a05d40bb939f1e9a126cb4b50a5adf2131c48590a50f723d22852d6f9098e242c85284cf28d6231486b560195f63cd4ba7930b2b5e5534437955f2f864f6e7ac93db14e21b4c9764e5fadf20e2c7a4546badf2131c265963110de24241d284cf1e2247149ed849f04d25b9c368946b2dda397c98d50a5920e4294b7c84c7121658042658df5184a45c4267886f20563194482913b1712562c6fa887d120a241c85296f9098e242cb0084cb184a45c463284cf247e1df4420878f19425e9453890112e2d48fe6fa96f9098e242c4828907214a58042658c2522e2133c4378c65121240ecb218a71247e3284a1d97a4ab1742ccac58f892c864ab46508a710d265e9289dc86f227651b4385878f2e5a50dabd2cb0f15f63cd485d974f26162a14ad7954d2abe242c4828ec910de5f446128f1119c231e495694610d1e42fcb0e9231286a4fac91097c31eb24f6cbd2908ea47f5be4263890b10de132c267903b10523b2481592cd25665cc4765945523be48fc8464f1192163c44b8887810ef65152a6dd0a31bea2c3c543947722de2becad790bb2a9a5be4263890b099e557ca6d8b89249a5f64538575da4ea5242a84d61d2b5a5422ac9d25d203a564c918975d2c5e50d2b7cd6f92c660d1448454b1a962475ab19d6331211419e8a083bd120a15a48335633ac66241ca0196f90912567cbbb87b12d7e4aac7d35633920e500cb7c83d92eee58cc244957b24ee4aa4acf95cb074a09b4ad492012b661214b9788c9094e128cae493cb2d8e521c94196b3088a4d0cb3694e724794f2e482859f2c4156a6b7c848924ee241cacf83a52b524aa495b93cb228224146eb95c92256167c7d15277a4ee5be2ad4c73325535be40e692a92df25ddc13695a9242d4aa695489072df25ddcb1c8908a9af1a1441e921ea553241cb7c89092b3e4aa424483a52eee09b4a6b940307b2577c48396f91212567c95483d92eee5d1435496e1118a12241d28f7704da535c39c92d30ad24ad4ade95f10c46551c7ff86ed1d6e3e6475596c324ae05148778471031641caaefc9052556577c838906f273e3bbcb62804503225b0ab1cd6e12b3e23943be9638adf3242448396f925464c74ae48905077a599c78052a3920e5ddc98e89052556242cb7096f925464c74a7c8904a5471aa495188c50dce187cadb8909093e57b40ba82b91e9a5bf4b4b923ca63b5be4719890aadf35be4483931d24c224141de966712114c7648396f9263a242c48396e12df21dec3c094552432241cb7c877d2eee50bcb6d81752b1a242290cd2a30e721b34af8531d920a0ef4b338908a4c3498448589072dc2239c325931d27ea24244d3877d120e41b4bbb955b2c664e7413683a52432599cb3883431db641549cf803f258a38d496490fb268e0c54188835906ae0d6c9cd90f12afa3aac8e28f1b27414af641388291d964af4989969eadf337d458796f921462d7c8b0890b0d52241cbbb826d2dc24a8c46297071212319424f88b31eee0e9467094532d76239c97c87332fb24714413882914e258cca018ff729d6496cbdd95cf194247fc1a3939f18f2431409f9033211630448b693f52c9e38bca6d932f28d15aeebbb89091216241cb7088c5074a09b4b5d97772df2242448589072dc21aa49519185104e20a4b199223120a4aacb2c92f51e995966483890b2df25b8435492a3230a209c41497772c66488c48289092cb24bd491e9539120e5be4484890b2dc21aa49519185104e20a4bbb88b32c66488c48296592f0a4aaca0191c5074a23147bb849f04da48f475880932d2e5fcc99397ad29be21c482791eb074a413c7a5969f2aa61e6489b92a6a3d73d2c75695530fc647aab5dd1ff06860d1c9cf96bb2daa072486253f59216239c97c8829104e50dc9fa55cf91ce192c45795cf21b64d94b958f572d3943161d291ff068e563491e942d007e38d41c98905200a45042b490c524fa3a54a2352f5aeee072497a57ad812624141de83a52cda0394bd691d10a2a011480291ed1c19488e86d88e5115e1aa439c92b32be2437491186cb10fa218c9a495d0adf32424780c90b120e5ddc13683a51e02242c48396e12eee2394b1994032c721aacae797072df22414955927521813c068ff8343068e4e7c81496332ab650b489d8904adf3)))) (q (q (q (ReplayFast.packedGroup 6 0x59f44628e452d1e5cbc722568f828e126cbc581eb1bba073c0e0823127465a3c2b38ecaad1f23943d890d89d97126c8e28ecb2d1e5b8a722ce451efe09a404e88c5077a53c40a3849b2f1607ac0e781c1039608c480f923d2e924e8c267909f2c763abca834e45920a1ce44828dd99efe09a404e814709365e2c0f581cf03823762720ce8b1ca9481e4828569240e39047228529221649f4b0a5407918a1ac439994072c6a3dfc1d2809d04d2239c24d8dd5049e07040e481cb23fe4d2ca16958d247a58ec4828eaf1f6a209ca07856922825af2a03d4071efe58d2a03c6b10e66192ca0388c5093652048e2881d104e20a4b1a93c326ca02740a3978b056a545c0f5960d247208c4757921d2745520635887330c96501ca40809d2c69520646286b12cfa5202a03d40704d253ec48150079efe58d2a05d40b200d376611895f09ba7374c6ec4d8fa4725e2a9acd23926b23a9a8d5cf29161e42ec8d54d95a7d6320476a93c12ad946b63fd91ac9b27364c6ca8d8f09363c1aa59d4b32a1155b6ab691872312456479c5325a64a4fbabdecf7f121246c492582b5247145be48482b5236137666ec81eaa9e30724a784eff96963bfc8c0916f1b7e2c3c57d90bb2b5e5ef26facf3323f63dfc5a556f9812e041488d5541874a446aaaac48b2aa945f648483a522f9493e265924ea9c73094be156c9961e5b2279ccf39099e538aa94d5432f7f5efca9495409eff3dfc48296f9098e37d4483890928064df401f975d12162314354826d1e22035406b90d7238a052424d923903ee1bb49d1856d278a414483a82471d4e53f4adc50d7adf2131c48584cf0996231486b87b720993c467bf89052df2133c26384cb1e2237d4484937d008a0e946c58e37238a06648404e37adf2133c26384cb1216231486b87b7209937d66fa8b0f1efe2a1c8b78e3728ee241495c937d0a46241c48496f9099e131c2658f11280631946708c7912162bec95690bb0c6e21bcad786910d1a553461290bf1cbe328492692ed1c46035406b80d902965c5c85194db2fb245acbb68b892c3a48c4a1a93eb24425f0cb00949f1f72560c757849b247207dc5af820527915c5e31b96f9099e131c26597171c3a5dca926ce5f194237d49be8523255a1a3434890bf2df2131c48584cb184a2c3c7bf8a8728ee45bc57d95af2176553443786371c6e241495c8c651212133c7888ce118f2130425d8a71249a4cdc8b5976d2c3a48c4a1a93eb24425f0c7ac8b89049e090c355870b093602749ff86572dda4e6c08486d303ee5a84b0391c52b5a4d04be34e5f8c6e3dfc4828a872df2131c48587b11cbe3b1a7bfc63726fa3dfc01f890712125be426784c72806242c719975d1f5e4c4c9be8f7f007e5be426389071212500c719975d12162314354856927461bb41d297e8a6274c4cb219212afd309b4bf44e33adf2131c48584cf0d5223142b487391c664c4cb2192132a3e5a82719d37d1efe00fc022852312125be42638907121638cc5c4944d238a209c414955b27ea1edca58544dadf2093c263890b118a1aa49be8f7f007e011429189071212133ca01944d2dfe5904bda918504da2424a4897912d3146167d794b09c6729c46fa8a850e7215a4b7c84c7121638cc46286a921462c3c8b78e3728ee4614650937d1efe012c608803f008a09b44838909099e132c7889403074a338463c8f3124764714612955b16be5eec9d18e312abe1bb48b8925d293e4cccaba81452fcd48eeb7c84c71216231426784cb21ae1edc826555ba806556ca48923b1e9a5e74ba38f99042e086492b5185a6fa3dfc01f96f9098e241c48484cb28064614bae96f9098e4df429192bb2fe5461648587b10efa3ebc3549185218e209c91157f3901e242c3d888c51c6615a439c97f3254a394474b4f7fadf2131c48584cb099e18dc7bf90112c865c5a7bfcdf526fa148c956868d0d263dfcb7c84cb099e18dc263890b10de40ac764877d0f625cc4be54f7f99425be426584c7121618dc267886f20563dfc5c48b0f15f63cd485d974f1c6e4c2c34890bf184a24241d28c651e22338463c890714e24554aa6955f1dee5db4b0e9231286a4fac91097c32146527c24d809d27fe54d45af8d8d2aea57747ac95ad150a52cc1de80ed1be2304416e8f86a6fb18dcb7c84cf098e132c48588c526fa42946088df5161e564c543916f1c6e2414b7c84cf098e132c78897d1120e2424a0192ab2eba51dcbdd916d074a09b4bdc890b118a1aa47bb9577237a328463c9025184a45c46328ce1098212ec8e297d91712557ca5995ad203a48c4a1a8149013a48e49c893eb01ca379cb69971b24414df686b87b7209940968128908a37b24241d297d104da564c48297b9120e5be426784c709963c4448588c50d5242941de877d071a1ec48c291bd238a40943fd937d2fe6474428a90051c1a3e1c19e97a0aa3f547c31096d8a3bf503c8ef5593adf2131c48597d112120e9426784cb10de40acac990110e36147c98996432bf255843078f6d0cca1982ac9d02512114976a598ff719de4974ac98e2921a15f4685289092df2131c48584cb099e2bec43797d128da241454392b927b61ee43d889a90f6e5a1c6508ffb207622547658517255a518433286690cda472cb8f8b8904865f6c7c4571f982237d45878f35245638dc98590bb2b5e) (ReplayFast.packedGroup 6 0xfc92581cf26365ebc6d08905258e44d49ce85bd27bd4f0eb1a82691efe052404e849b03d60e9401f93831b8a492c0e493c326363684b8292c69ba741d41348f7f0292027424d81eb1ba608bcb67819b120a1114b7b5649ac6a09a4b2481c11efe5bacb24963512120e9404e849b288a5e2c0a58f7b1d255bae32096eb238a501cbe556ebac92241cba99409280e1df4b755649a80e241c484967d2c6a3dfc32082692c921df4be596eb10de5b9c8e28909013a3e1413483a51bc24fc4399933b02960524b8e865b1cba3d6ab13c9071ea237c4b135649ac921fa4a7b5407920e116417796351212126c1d2809d280e58d4484809d074a241c73a94ed04d23c646d25407ae3a09a49f89407077a55046f892e11ea139d648381c12f4e39d4b1a809d09364f3a99dc49b1b4a446c99d931aa18b4d2c86253bba776448ab67d6cf1bb2242ab67c2691efe5b3a954d2a92c69432e7bf90caaf375e6cb1a53599efe4d6282bcde120ad471e8e38902a60f3dfc9835541aa82240a7f5c1c11fd54e0e13480e49b370e94b1a5649ae465922b3ed6352cfa242aa78cf7f29e15dc694a9770ae773784b9d53cf9efe4f3a87ec1cb21f95efebdf8906aa5354a44834dcd920a0d1494a849b215207ac0e78dcd2c3e3d3448183a521f2366c9c181c121514e0e6f08f610e6a15a49c1824f2841587eb9186412c3d3fa66df8fe926a53dc61a18908aa5f54bc7ea579baf363ba27b0cde11ec14a561a99786adf34c44a0d4f61a81e5cea7bfcf7f2c6937267bf9634a12b4254485571dae3a242a89cd13912155d3eba7890aa00f401c4855407a80e242a6ddcdbb12155586ab0890aa3af475c4854fcf9f9e242a8fbd1f712153b2e765890a9da33b444854de1918a242a95ed2bd1215477e8ef890aae5f5cbc48551c3a386242a84ed09d121557c6af8890aa9ef53dc48556ebadd6242a9f8d3f112154c86990890aaf975f2c48556b7ad6e242ab5ed6bd1215473e8e7890aa7b34f644855651aca2242a78ccf191215597eb2f890aac3f587c48554f5a9ea242a7b1cf631215503ea07890aa7034e0448552ffa5fe242a916d22d121549b6936890aa0fb41f4485504ba096242a824d049121540ae815890a9f6f3edc4854fb99f72242a7e4cfc912154ade413890aa8072074485562191a6242a7ccc8dd12153cee414890aa1973ac42b190cb26b14c6e24d931aa12b58d4b6b967d121157be6ea95eea887510c482571d8d6223143d889050b3e5c727adc14b04d20274b4f8f5b212a3d440ca8ebd1e7544e646291392bad4eee6ea93ba9f9f2414407977d118a3f2439c85291f9d5e6e7bf979b1f315c76482971d2c41435686a87011efe09a4484809d21aa073c854941b030a4d7c26592f7120e060c7a684cb05de500cb7e92b726220eec6f090ac9fbf3f7c48550d5a1aa2314a0e890aadcb3d348b750d5a1aa1fcc3f685a10b4650749f0d3e11215435626590d505f20bdc21896e4a1ab507448587ed0fe6436441488272566241486a941b0306061426589072dfa242286ad41d12161fb43f990d91052209c95989052b1e3c3441f91c521aa127c13487f10fc637247b0941d12161fb43f990d91052209c959890504d2563c6e496f91e1a549c42191c521aa127c94a84cb0fe24c9c9e18f71263e10d480c82830526242404e8f5b220e51bc7a84f6192125be404e8f612dc13dc67b883fb03c636926e4c3a512115b86b4f8794ac93242c40e9648a00f242404e8269200e1ee4b7087b123624bccbc5849b1b1e0ae412581eb05e24b146e48dad1d553b463d88f631da136b6b3e84cb269536a66d48dad01c9363e134890922de363aab0d5610f02473a8fbd1f70d623c2a8bec8e51215507e462890aa1ef073448581cf118a3c32983c26912124c1c87b5133857251bc1b651938f62242a888c1cd1ca9475e4628fc921a94c1e04e94f09f9f1ec42b48fcea777440c6d293bb260d5ea613497a921f147de8fb91d69b77239c8154de19bc207ec6dd9111232644caaebc5692bae507c3e4541dac6a3dfc0e68269098e24241a2848d283a0e9404e96cf22fa052c8819327277637cc7558da51e26039402380451b4e3deca5386391eea16fc9ef916f26b24e743be96709e2758d47bf8909068a45f4a0e83f12c6a3dfc13489092d9e07342468345074a027488193bb22fa37cc755812102463adc7898e071c22131c9c4959f121258d47bf81cd098e478c1a28e11120a0e9413496cf091a027488193bb22fa37cc7558f191b49567eacf83951c1e467c1e58f1720be0df475086f1095208e2708d635120e3844b5a89089f03187c37886de9c2338442638f81242e3dac47394f72486384490b88e7264a0f647bf8909236239b41fb941c9ed73dfc2638f6b20ea4cd47089217091609a47c097852aaa3f1c914856d029621bc8e795011ede1994484943b21855e1670884c7120e5e147bf81cd098e384490b848b07b23e047b5886f239e502414194a72492128c253826925025abc6ce9359013a2422b57c4c7120e5abc48455019126226481d5281920e0ef413482eb058a4a04a80943d21c64c9c9d591a8a66b38442639334ae9f2d2c5878afb1e6a42ecba791fb1dc236fcaaf8eff1e822e2454397b724f538461a289089c0b37847028e111229592648588c52c9159f67bf8269013a)) (q (ReplayFast.packedGroup 6 0x3384632902b1f925fac72a8ff3238a159c741933b2eb239ec32b95dd2dae052c612976d15f63cd47bf8b4b23025d3caaf817d2e6e4b14980931aaedb5db4a594e83ac6a09a47bf8909074a3d8c97981ed0296195c32d8ea51d065d6487c95a11b321c9c12e919b20ea4db475186dca6774bcc57d8f35169646048b18f312c6a242404e83a519425c8c7b18ce118ca29c46d2933b1e6637d490581df1b7e2dccaaf949f28155d662d697589ecf21bc75796350c6e070481593cf1caa07fc1018207238a3d9cb9e92571b32130425d939b270536ee4849635013a36ec7efc26929e136ee4849295068a21bc3208dbb25520d1c7538eaf1fbe48f4b1a83a52e463dfc1348ef92f1a58d41348f7f1212126c04e83a525e60ef4a5c8069049e37540f6814b1ef64ffc6f88f86af1b5e34b1a8909013a4bcc7bf82691b9a50ec1a2886f0c8236ec95483471d4e3abc7ef923d09360e94b91814b03be051c7bd86572de24ffc6d290f90dfe1bec9dc8de71b2e3aac75e82b905864bec70393971bfa3b641c384bb1cb53b66a108ed90c82402c8ef903924dd5e36bc581c1049e0934bc691112ca23ed4a109441281e220c485540f9e76503c8338fa29df32424b1a82691efe126c04e83a5120a0ef4a5c8069049e09246ea8ef91be23e1a954d63512120d0c8b75723a83a58d4b9182691212133c954809d29e24bcc57d8f35169646048be8ca1171258847cc8c65287648acb1a972304d23d8c48484cf25520274a7892f315f63cd45a59181093645f41d28ca11712338463292f72c8a07045af8de12dca42744828a851e5236fc8fd955f19de3fdc7f4963522fa133c484934b120d3fa64838fe9247a5634b3e95d7253a31e478f920b1dce460ca4f94e2a45748ac6df8907184a3fa4aaf958d05e231e4a458905150a46acbe18f6319c2319497989070c6e21bc484849b2c6a02746778ff72306323464787d30fb63fe48618659212a1ce42b4814b2c1a39f430f8fb6adcb58d41348909013a53c40be96e526314bdeb1a84cf25ed3d8e7b1972f2c6a2424979941d2f7a027431b8d9b280621a44838da11bc24a94267903b1dd60ef4bb88f249dd724147758ed11c8249b2952d4b92696241439c8569254a408c8a285232f513d8eb97941d2c6a242404e8637120e3d8c178965f099e09a4a78958c9ec72424434941d28065cbc8a08d9b1ec640ecbb88f249b4358d4a0e972f1212241c04e863705e2597c267958d04d253c26d4c2691b523e1c6d08d9f27053d8e2678fb4ae5f5074b9757bda83a5ef4267940310d240ec7b18e8d1e4936462d68d90af7b4bcc484941d1b36500cb1a97bd1ec653dc9ce8e3b1d1a415cb4f85ad1f6a546c8a08e95077a241ab4fd6351ec63a34134809d1c764e7431b8d9b10d25a7c7da914522825b7c74a54f7af7a2d7c9798637121250746cd940310d22bec79a963518ca53dc81d904920962e24954917d1f3233bc43e8907184a09a45a58ca1283e59f404e9181068e0d0cbc38c7924f631e4a018869207645f457d8f3529ee4aa45a59181194230944838637209221f46778f991712412c7b196350b5a16a42d7951526ae546c98286710cd21994915974f1fd247ecb0e96c9248e4dbc9bd921f0f9e0b74bb0913912095b26b6485af150e2a14821976128315b26a4f96c9242a550a93dca711b4a5a7c799920b1fd2587493d92ff0d0219fc9d481cf20fa241293dcafb1e6a2d2c8c08a711e6636fcaaf90bb16be58d46fa8b0f24f654dc90a922127d63b54ab693c1190254a48a48f3d16e62dd4850953b0dee14a43488efb1ef9415e8be878520ad3a566f089050e7215a49368e951d16481c7568fc9245d550e79e92212a865efc6ca57bda5e65074434963512125ef47bf809d238e0d1ca7a890925e65074b1a809d1b36500c434939d20525c8c38089072d42486c134969f1c5540a69ce8909238e4bcc7bf963510d25cf413490290b5a16a47d0814b1b6553d6a7b890704d20704a7a85ad0b523e840a5947ca9eb58d41348909013a40a4a78923c9c57070437f8e2b29e940a6b1a82692052242404e8d9b21f23664a788edaa38f5074a01886922fa1fc481d57bd921250746cd940310d2507c8be87f12075507e8ff8906a5e75074b1a92f3283e5ef2979d63504ea242404e941f007e052424d92f31212471c3be89092c6a507c7a4938723624c9c9ef52f3874a4e1c8d892f301ca0ae46e38dfd1efe05dc82a81eb1c0e379c95f97af1d5624146d5961f03361114b1e891523e6385480c52bfacfa241a8e3c7fd238d507e484941f257d471e3fd91c6a83f58d4bc38f7f283e5c8c267924b1b6a45f41a1939f203241d40e78275013a51146f081c90292126c0f58f81218a241aa0fd24b039e507c78652bfaf0e58d44848f7f249602746da81c9074a0d0c82a8f4d273e00fc4379383257e133cb919019121200fc6e9907504d23dfc0a4809d093607ac6f3924b0382073c8dd8dc505721064a479107088a0dbc6f7946f1c0a0a4c70989050816188c83e4dc59b8a00fc6f082692f5e3aac4828eb71b4257c493192c724a64e7474c52bfac6a24247bf809d074a492c0e48f4d007e4e0c7578343257e36d4bc381cf038237841348149093607acb5b93e10ace364c9e19327210a08c49d150859efe4214b1a82690292027424d81eb1b8a) (ReplayFast.packedGroup 5 0xa4c80c534b9212241c8c996352696132c9794e219c422414295977ca39f50748e75649a83a59228bed41d22f94adea0e92b69ec350747b04fcfa83a3f3a8fbd41d23ed3786a0e8de0aefb5074bbe890aabe35074af85321a83a4c82b9dd41d2e755adea0e96b6a45b507491653d3a83a4f4ab60d41d2d81464ea0e91929f0b50747c250d9a83a4362979c90725e621bcb9191ff0efa18dc42b8f3b0cfe1a04338903b1212372424d9635013a4aa4a0e943b218619640a5934f2c1a48e475793812d813ceea0e963523fe5c8c3be92f310de40ec1348f3b0c6e40ac42b887d10fe50248e289091b92126c04e83a528763f7c96692b3257a5aac86e91d703825d4c78c51d79bc21ce48eb8fc90ac63bb436e86651d4619647528e81122d3f7e8ff97230efa4bcc437903b121258d4a1d8dc925520e9404e8fdf04d23cec31b88572812471424d8905077a3f54b3e978b039e072c91c923d1d5e01a46d49001121536a66d48ded2d823e1cb138eab2f5e46b488d8eb90082159cbac9618af175c8c3be92f310de40ec484963528760e941348f3b0c6e40ac42b8dc9013a5e2c0a590c30d1a19a4332866d2c2e3694b1887fb2b1e47448e194d6ac2f4bcc43797230efa18dc42b89092c6a50ec6e482692f16052c861866d0cca19a4b0b809d09364f3c6f083a5205651c47db86df0ac23f249b88f5a9e333c647494fd584d20704ba994ed1fa947fea0e91ff252a4bccb1a8f4910de5c8c31b902b23624c9c9548909093602741d28f7f04d2363ca1d923926b2052cb7693bb1d6243f432d8d910b7e16e4ab0856d0cd21e543369687219147feb1a92951e924bcc48483a523fe46c415c8c11013a126c8818ca12e4635fc7578d8105e25d2463c8a851efe3cd48a08fb91e7618f48598671287652ac8035141ac6a4a547a4886f2e4618dc8158ca11212027424d83a523fe440c60891b105720bc46bf8d8118f25d2454289051efe3cd41cb91411d5e09a40be92c52bde0704127911116be2e248e293d92cfa15a439c933b0b0a5af279ad2f315f63cd479495c51696458c6df916d2e463d8c6709635161e3bfc85d95af265e309492e9083171209a4128824f258a57ba94ad2a91ec6242424d9635013a0e94b9192f3068a4a541a382691fbe4d6491e8eaf10de50ec6f0967d1b76304415d930300824bec9c18dfd1b8e4e5c31b83092056111c7e48e551fe647142b397591cf65bb4a8a93172ace3a8409090a71fa136ee31b92f315f63cd46dd8f7f169646048b18b891e623d8cb9189092c6a0e9404e849b25520d1494a834704d24d647ef923d1ece2d7cb3e8de1287621bc7578c791942))) (q (q (ReplayFast.packedGroup 4 0x494c7108fcf1d6a3a9c04890a89f0b58d47c289071b0a132cac689089f0b241c98389050ad258d41778f85260e241413484cb0e724d2c6f0973b1ec24f4c95b88492c16127c1c78f71219647da983d635260e4d2c7bf82691bc2242404e8dd122fa126c6ea8ddd039e43dc86c814721c24e34a0e8eca9ba358d4979890909960e946e88906a60f58d49838f7122dd4c1eb1a93071ea2242404e83a527064bcc92796491b0a4ffc26596fd1f6a50146bf81852d9a365c7558eb9217a58d42658269030a5b5448383bd1f0e48b47c997a0a80b58d41d2809d1d4e3d34a0290fd01e60e6a916cde1245a39e42b68e3ea17b58d40e78f852df1493e97989092dfa493c48356fda5e60bbc4835307a60e5bf285cd0b91d4e42f488656fdac6a2424979934b1bc20e9426596fd0392072c87b96b7223a0ae497d91b106de0dcc6fc8f711e9a534c98884352fde5924a518906adfb58d497984cb04d25bf497984cb12125924a518906adfb361412a81852dfa241abf7d7ef2032457ab7ed63525e6242417796fca60f133c48492f322fa528c4834fb5ac6a24241d7809d25e609a47da9649260e4ddc0208ddb2fdd4c1e98396349b0b58d46c28d8903925be27dad63525e6242417284cb1f6a4c1cb1a8909075e0274979826926ee01049865019897e) (ReplayFast.packedGroup 3 0x203ca4692f327760d0cb7c54ed920a53b4a7c902f077a53441c584c10976473c15c913306da50246f79788a59b4b3498396352c9253e4817927507160e34990941d27b14b36482880f259a523474996c126be506c0fd8185215a3d3485c56c1ad824c82983d2f32c6a4c1c48284cb0e7237842b48f851afe360c85e8e792be20be49a58f851afe360c85e9307120a1ce46f085691cf20be47168908a6974d2c1d28908a6974c1c482856926963784aeb94211f9538b6b1a8e2d260e24142658739074a50849034f85ac6a4c1c482856904d21ce49a58f7f1bc23e14b24972121aa203c6c2943f1f46510c30f81cf0db2)) (q (ReplayFast.packedGroup 2 0x9a417794a520da549c22c83d71dd25e6cb77841724124e6ca2f973f21d236bc6d19014a2fb45f448489072c6a4c1c1d2964923263dfc04e877d038209a424d94f121524b34b1a93072c923dfc0e0809d04d242a410e94f109360e943be8eb1247a53b498396351d620e94b2491931efe02743be81c104d2) (q (ReplayFast.packedGroup 1 0x2424b1a917d05de132cb38917d2c6a4c1ca9382c505de132ca52906d2e6a07041348f7f07ae5e9c7539311267a47747f5952eaa4f45f4b1a93070996) (ReplayFast.packedGroup 0 0x90725e6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x840009060000080a00000000000000000a0084000000820000004000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x840009060000080a00000000000000000a0084000000820000004000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x840009060000080a00000000000000000a0084000000820000004000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 53, 59, 86, 91, 101, 103, 173, 175, 183, 205, 206, 212, 215, 230, 235] 0x840009060000080a00000000000000000a0084000000820000004000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 106 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j15.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
