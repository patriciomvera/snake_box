import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1d636c6588b)) (.fork (leaf 0x1d21a432849) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1822844e899) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1c237c6b89f)) (.fork (leaf 0x19e2bc4888f) (leaf 0x11862926c))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1b235c6a8d3)) (leaf 0x1ea2d4598a5)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ba35469855)) (.fork (leaf 0x1ea1d439865) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xb212422809) (leaf 0x7a0d416825)) (.fork (leaf 0x1762bc5582b) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1de3b4758cb)) (.fork (leaf 0x1b627c4e89b) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xce595242)) (leaf 0x1822fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xde1ac2782f) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x610a212422843084)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1d239452865)) (.fork (leaf 0x16a2644a893) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xbf57723a)) (leaf 0x1f22e45b899)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1b235c6a899)) (.fork (leaf 0x18624c41803) (leaf 0x10d613424))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x2023f44087d)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1de3ac738cf)) (.fork (leaf 0x17e2844f88f) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0xdc5b1360)) (leaf 0x388390660c818a30842044))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(inc h 8 5 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 4 3 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(prev h 12 5 (by decide))⟩,(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xfa1b43584d) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x2023f460881)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ce394718c3)) (.fork (leaf 0x12223c46889) (leaf 0x139842))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xb6565234)) (leaf 0x17e2e45b837)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x10760740c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xda19426845)) (.fork (leaf 0x17e2c4578a7) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1422744681d) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xd5da4246)) (leaf 0x2023045c8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1e234467851)) (.fork (leaf 0xf61dc39863) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xa611421803) (leaf 0xda1341680d)) (.fork (leaf 0x1722c454889) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xc6d8623e)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1f637c6d85b)) (.fork (leaf 0x15a2744688b) (leaf 0x13583a))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1f636c5d89b)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0x12789e)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 1 6 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 10 6 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 6 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1da3446688d)) (.fork (leaf 0x1d61ac3184b) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1f63cc758bb)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3bc3f8700df1b43384f05e)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xc214426811) (leaf 0xb255d2b8)) (leaf 0x17a2d452895)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xf21dc39837) (leaf 0x131832))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1622b41882d)) (.fork (leaf 0x1da2b44682d) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x15e0c41782b) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xd1d9c336)) (leaf 0x17e2ec4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1e2344678cd)) (.fork (leaf 0x1021c437869) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x18620c21803)) (.fork (leaf 0x1161a7) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ee39c638a7)) (.fork (leaf 0x1aa2d44e895) (leaf 0x12be50278))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xc357f23c)) (leaf 0x1f62f45d8b3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1f23646b859)) (.fork (leaf 0x11e23445883) (leaf 0x110619268))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1ba3544e895)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x2023c4778b1)) (.fork (leaf 0x17e27c4b88f) (leaf 0x146685286))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xdf5b736c)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 111 [112, 109, 103, 127, 79, 47] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(prev h 0 5 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 87] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 9 5 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 5 4 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 13 4 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1be33c6588f)) (.fork (leaf 0xfa1b42682d) (leaf 0xf15db256))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x4f01e)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1e639c718c3)) (.fork (leaf 0x1a228448889) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xba56d236)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x104a07) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xba14426845) (leaf 0xea1cc2a853)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1da394668ad)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13f677282))) (.fork (.fork (leaf 0xda19431825) (leaf 0xd95ab248)) (leaf 0x1a632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x13e25c0f817)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1b22644b889) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xca58d240)) (leaf 0x1822f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1c23746689d)) (.fork (leaf 0x19a2744680d) (leaf 0x11562326a))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1f63cc5d8b3)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x14227c4e891) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0xe45c124e)) (leaf 0x19e3346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(inc h 2 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 18] (by decide)),(inc h 11 6 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 7 4 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 14 7 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x19a32c4684d)) (.fork (leaf 0x1d61bc35863) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1c22844e891) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1be35c6789f)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1f63cc758e3)) (leaf 0x17a2e45a835)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xea1942a835) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xd216424809) (leaf 0xde19c17827)) (.fork (leaf 0x1d62ec5582b) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1f63b47586b)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x122894)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xfe1bc2782f) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1aa2d44a893) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xc157b2f4)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1c23646b859)) (.fork (leaf 0x19224444809) (leaf 0x10e615428))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1da3345688d)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1de39c678af)) (.fork (leaf 0x17e2844f81f) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0xdd5b3364)) (leaf 0x1ce33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(prev h 4 7 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(prev h 12 7 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1be3446788f)) (.fork (leaf 0xfa1b43284d) (leaf 0x12b826))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x5)) (.fork (leaf 0x16a2b4548a5) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1e63ac738e3)) (.fork (leaf 0x14224446889) (leaf 0x12263d272))) (.fork (.fork (leaf 0xe615429813) (leaf 0xb8569236)) (leaf 0x17e2dc53837)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1be35c63897)) (.fork (leaf 0xfe1ec3986b) (leaf 0x10960b414))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xbe16c2784b)) (.fork (leaf 0x17e2bc5382f) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1418d2))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x124898)) (leaf 0x19631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1a233464851)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xca13422843) (leaf 0x7a0d40e815)) (.fork (leaf 0x1762bc568ab) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1d239c728c9)) (.fork (leaf 0x111197) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xc8589310)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x19a2744888d) (leaf 0x11462126a))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1de39c578a7)) (leaf 0x10e1b1))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1f23d4728d5)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xe35bf24e)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 2 3 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 6 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(bitC h 23 1 0 (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 14 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x1da3346284d)) (.fork (leaf 0xe21b43584d) (leaf 0x12a824))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x110a1f)) (.fork (leaf 0x16629c51883) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x202384688a1)) (.fork (leaf 0x11018f) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xb4561234)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1ee1dc39837) (leaf 0x105e04406))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xee1cc1b833)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1f63ac5586b)) (.fork (leaf 0x17a2744d81d) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xd619431843) (leaf 0x123896)) (leaf 0x1161bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1e2344678c9)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x19222424809)) (.fork (leaf 0x1d22a453889) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x16e27c4c897) (leaf 0x12de54278))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xc4d82302)) (leaf 0x1f62fc5d89b)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1b235464859)) (.fork (leaf 0x19623c45883) (leaf 0x11161b268))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x1ee35c5b897)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x2023c4748d1)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x148689288))) (.fork (.fork (leaf 0xd219c31827) (leaf 0xe05b9370)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 1 2 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 10 1 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 5 7 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(prev h 13 6 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1be33c6384f)) (.fork (leaf 0xde1ac3384f) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x6704e)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1da3a4728a5)) (.fork (leaf 0x16625c49883) (leaf 0x125e44274))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xbd5732e4)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x12622c41803) (leaf 0x10c611266))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xea1cc32863)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1e23bc758cf)) (.fork (leaf 0x14227c4b88f) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0xdb5af24a)) (leaf 0x1ca354628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1b635c69893)) (.fork (leaf 0xfa1d439865) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1762bc558a3) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1f23a473869)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x121812)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1ba3544e85d)) (.fork (leaf 0x13e2444788b) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1de39c678c7)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x10e1f5)) (.fork (leaf 0x1822844f899) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0xe5dc4250)) (leaf 0x1d636c678cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 3 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 12 3 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(bitC h 57 1 0 (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 15 3 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x19a32c6288d)) (.fork (leaf 0x1d61bc3686b) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x112a23)) (.fork (leaf 0x1422744c821) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1be36c6b89f)) (.fork (leaf 0x19e27c4788b) (leaf 0x13783e))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1d239c728e3)) (leaf 0x1ea2d459895)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1aa34c4a855)) (.fork (leaf 0xf21d432835) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xb214424809) (leaf 0xea1941a825)) (.fork (leaf 0x1d62ec558a3) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1762744d893) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xcf597242)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xfe1bc3382f) (leaf 0x12d82a))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x640a813024043084)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1da39462865)) (.fork (leaf 0x16a2744a893) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0xc05792f0)) (leaf 0x1822e45a899)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1c23646b8c9)) (.fork (leaf 0x13224444809) (leaf 0x10de14426))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x17a2b44e88d)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1de3ac7386f)) (.fork (leaf 0x14227c4781f) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0xdcdb2362)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(inc h 8 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(prev h 4 5 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(prev h 12 6 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1a233c6588f)) (.fork (leaf 0xe21b43284d) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x2023c460881)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1d6394718c3)) (.fork (leaf 0x16224447889) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x11b806)) (leaf 0x16e2cc53897)))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1ae34c63897)) (.fork (leaf 0xfa1ec3985b) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xa213c2684b)) (.fork (leaf 0x17e2c45782f) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1da3ac728cd)) (.fork (leaf 0x17a2744681d) (leaf 0x13be704de))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xd65a5348)) (leaf 0x3045f0bc1702c050040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1c2344668c9)) (.fork (leaf 0xe618c29833) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1d22e454889) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1ae27c4b817) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xc758730c)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1f636c6585b)) (.fork (leaf 0x19a2b44688b) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1da394568a5)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0xe2dbe24e)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 10 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(prev h 6 5 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(inc h 14 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1a23344684d)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xeadce252))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1f63ac5d87b)) (.fork (leaf 0x14e29451883) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x116a2b)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x1388c0))) (.fork (.fork (leaf 0xe214426811) (leaf 0xb355f2bc)) (leaf 0x1ea2d452895)))) (.fork (.fork (.fork (.fork (leaf 0x103115) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xfe1dc39837) (leaf 0x105603262))) (.fork (.fork (leaf 0xd613425843) (leaf 0x720dc1a833)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1d638c6586b)) (.fork (leaf 0x1422744d88d) (leaf 0x1408d0))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xd2d9e33a)) (leaf 0x37c3f8600bf16c2b84f03e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1a233c66851)) (.fork (leaf 0x1021c437831) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x27c2f83f04007e0e81701e) (leaf 0x1322240c809)) (.fork (leaf 0x1622a453889) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1ce31c53867)) (.fork (leaf 0x13e2644b893) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xc3d802fe)) (leaf 0x1f62fc5d8b3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1c23646a8c9)) (.fork (leaf 0x19623445883) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x17e2dc4f897)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x2023c4768d1)) (.fork (leaf 0x17e27c4b81f) (leaf 0x144858))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xdfdb836e)) (leaf 0x1ce35c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 125 [117, 93, 61] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(conC h 10 (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(prev h 0 7 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 1 (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 9 7 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 23, 15, 63, 95] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 5 5 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 13 5 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1de33c6584f)) (.fork (leaf 0xe21bc3582f) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x5702e)) (.fork (leaf 0x1111a5) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x340580a012223846010) (leaf 0x125643274))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xbc5712e0)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1021fc3b86f) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x20238440861)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1121ed)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x142854))) (.fork (.fork (leaf 0xca18c22825) (leaf 0x12581a)) (leaf 0x1aa324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ae35469853)) (.fork (leaf 0xf21d439865) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xba16c0e81b)) (.fork (leaf 0x1d62ec568ab) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1722844c889) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xcb58f240)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1ba3546689d)) (.fork (leaf 0x10e18d) (leaf 0x13683c))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1ea3946a8c5)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1ea3545a875)) (.fork (leaf 0x1c22844f89d) (leaf 0x14685c))) (.fork (.fork (leaf 0xe21a432849) (leaf 0x128820)) (leaf 0x1d63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(filled h 22 (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 3 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(bitC h 53 1 2 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 7 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1da374688cd)) (.fork (leaf 0x1d61bc3584b) (leaf 0x1298a2))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1822844e821) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x19e27c4780f) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xe214426849) (leaf 0xb155b2b4)) (leaf 0x1722d452835)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x1ea1d432835) (leaf 0x103e00260))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x620bc1682b)) (.fork (leaf 0x1622b44682d) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1f63bc758cb)) (.fork (leaf 0x17627c4d893) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xd159b244)) (leaf 0x17e2ec5783f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1a233c668c9)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x12620c09803)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ee39c718a7)) (.fork (leaf 0x1aa2744c895) (leaf 0x13c848))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x11e88c)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1b235c64859)) (.fork (leaf 0x19226444809) (leaf 0x1348b8))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1be33c4f88f)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1de39c5786f)) (.fork (leaf 0x13e26c4b88f) (leaf 0x145e84286))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xdedb624c)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(prev h 0 3 (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 9 4 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 13 3 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1de3446788f)) (.fork (leaf 0xda1942682d) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x7)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1d639c718a3)) (.fork (leaf 0x1a224446889) (leaf 0x12363f272))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xb956b236)) (leaf 0x1ee2fc5b837)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xf61cc3585b) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1a233c2884f)) (.fork (leaf 0x17e2bc4782f) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1da3ac668ad)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13e675282))) (.fork (.fork (leaf 0xd219431845) (leaf 0xd85a9248)) (leaf 0x19631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xca15426845) (leaf 0xea1541a815)) (.fork (leaf 0x1d62bc568ab) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1d239c72869)) (.fork (leaf 0x1422644b889) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x120890)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1c23746a8cd)) (.fork (leaf 0x19a2b44e88d) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1622bc568ab)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0xe3dc024e)) (leaf 0x19e334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 2 5 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(inc h 11 4 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(inc h 14 6 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1da3746684d)) (.fork (leaf 0xda1ac3284d) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x15a2a4528a3) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1d639c728e3)) (.fork (leaf 0x11318f) (leaf 0x11f637270))) (.fork (.fork (leaf 0x109151) (leaf 0xb5563234)) (leaf 0x17e2e45b8a7)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1021e43b869) (leaf 0x106e06262))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1722dc1c837)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1422744a88d) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xe619431843) (leaf 0xd4da2246)) (leaf 0x2023045f8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1c234467891)) (.fork (leaf 0xea1cc31853) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x10210418821) (leaf 0xba1340e80d)) (.fork (leaf 0x1722a452889) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x11f88e)) (leaf 0x1f62ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1b23544c859)) (.fork (leaf 0x13a2444688b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x17a2ec4e89b)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x2023c4688b1)) (.fork (leaf 0x1be27c4781f) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xee1a433847) (leaf 0xe0dba372)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(bitC h 39 0 4 (by decide)),(inc h 1 4 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 10 4 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(prev h 13 7 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1de33c4784f)) (.fork (leaf 0xfe1bc3584f) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x79072)) (.fork (leaf 0x16e2bc548a7) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1ea3a472865)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x126e46274))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x11d80a)) (leaf 0x1822e45b899)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x18622c41803) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x2023c440871)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1e23bc738af)) (.fork (leaf 0x1be2844f897) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0xdbdb035e)) (leaf 0x1ca354648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x3a43c86d0d41a630849052)) (.fork (leaf 0xea1cc32855) (leaf 0x1308b0))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1422741081d)) (.fork (leaf 0x1762bc5588b) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x7a0b41580d) (leaf 0x1d239c54869)) (.fork (leaf 0x13e2744d88b) (leaf 0x13f84e))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xcd593242)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ba3344e85d)) (.fork (leaf 0x15e27c4888f) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1a233c668cb)) (leaf 0x1722d459835))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1822844f891) (leaf 0x15069928c))) (.fork (.fork (leaf 0xf21a432829) (leaf 0xe65c5388)) (leaf 0x1d633c6584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(prev h 12 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(low h 105 [106, 109, 97, 121, 73, 41] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 6] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 8 3 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 90 [89, 92, 26] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(prev h 15 4 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1a23346584d)) (.fork (leaf 0x1d21a432829) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1c22844e899) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x15e27c4788b) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1ba36c6a8d3)) (leaf 0x16a2cc52835)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1ea35469895)) (.fork (leaf 0xea1cc2a835) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xd212422809) (leaf 0x15a29416825)) (.fork (leaf 0x1d62bc5588b) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1f63b4758e3)) (.fork (leaf 0x13e2744d81b) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xced96242)) (leaf 0x17e2ec5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1de1bc3584f) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x2402803004003004)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ea3b472865)) (.fork (leaf 0x1aa2644a893) (leaf 0x128649276))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xbfd782ee)) (leaf 0x1822e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1b235c6a859)) (.fork (leaf 0x18628c41803) (leaf 0x10de14266))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x2023fc4087f)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1de3ac738af)) (.fork (leaf 0x1be2844f88f) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0xdcdb224a)) (leaf 0x10e1c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 8 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(prev h 4 4 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(inc h 12 6 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1be344678cb)) (.fork (leaf 0xda1ac2682d) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x2023e460881)) (.fork (leaf 0x16a2b4528a3) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ce394718a3)) (.fork (leaf 0x14224447889) (leaf 0x1398c2))) (.fork (.fork (leaf 0xb615429813) (leaf 0xb6d66234)) (leaf 0x1722dc53837)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0xfa1ec3986b) (leaf 0x1328b4))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xde19c27847)) (.fork (leaf 0x17e2c45788f) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x17a2844e81d) (leaf 0x13be70280))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xd5da4346)) (leaf 0x202304588a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1a233c48851)) (.fork (leaf 0xee1cc31853) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1d22c454889) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13065927a))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xc758723e)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1be36c4d85b)) (.fork (leaf 0x19a2744688b) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x17a2d4568a5)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xe25bd24e)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 103 [104, 101, 111] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 1 7 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 10 6 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 6 5 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 14 3 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1da3446684d)) (.fork (leaf 0x1d61ac3182b) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x10e1a1) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x10d1df)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x138840))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xb2d5e2ba)) (leaf 0x1ea2f45a8a5)))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xfe1dc39867) (leaf 0x1318b2))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1622bc1882f)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1422744d895) (leaf 0x140850))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xd259d338)) (leaf 0x17e2dc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1a233c66891)) (.fork (leaf 0x1021c437851) (leaf 0x12e82c))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x12222408809)) (.fork (leaf 0x15229c52889) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ee39c53867)) (.fork (leaf 0x1aa2744a815) (leaf 0x12c651278))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xc357f2fc)) (leaf 0x1f62f45d8ab)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1b235c4c859)) (.fork (leaf 0x13623445883) (leaf 0x110619430))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1ea3545a895)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x2023c4768e9)) (.fork (leaf 0x13e25c4781f) (leaf 0x146685508))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xdfdb824c)) (leaf 0x1ce35c678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(bitC h 46 1 0 (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 0 6 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 9 6 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 5 4 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 13 5 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1be33c6584f)) (.fork (leaf 0xe21bc3584f) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x5602c)) (.fork (leaf 0x10e1a5) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1e639c718a3)) (.fork (leaf 0x1a22c448889) (leaf 0x124e42274))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xbbd702de)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xf61cc2d853)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0xd9dac248)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ae35469893)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x4207c0e81b)) (.fork (leaf 0x1762b45588b) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1e23a473869)) (.fork (leaf 0x1422644a889) (leaf 0x133e604be))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xcad8e240)) (leaf 0x1822f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x115623444))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1ba354668c5)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1822844f89d) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xe45c1380)) (leaf 0x1d6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(filled h 21 (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 3 3 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(inc h 11 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 7 5 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(prev h 14 7 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1a23346284d)) (.fork (leaf 0x1d61ec3786b) (leaf 0x129822))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x14227448821) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1be35c6785f)) (.fork (leaf 0x15e27c4780f) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xc214426849) (leaf 0xb0d5a2b2)) (leaf 0x1ea2e45a8a5)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ba3646a855)) (.fork (leaf 0x1ea1d432855) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xee19c1b827)) (.fork (leaf 0x1da2c45688d) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1762744d81b) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x10aa13) (leaf 0xd0d9a244)) (leaf 0x1fe2fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1de1bc2782f) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x11620c05803)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ee3a473867)) (.fork (leaf 0x16a2744c895) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x11e80c)) (leaf 0x1f22e45a899)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1f23646b8c9)) (.fork (leaf 0x15226444809) (leaf 0x134838))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x17e2bc4f88f)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1de39c6786f)) (.fork (leaf 0x1be2844f81f) (leaf 0x145683286))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x12681c)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 0 2 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 9 3 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1be3446784f)) (.fork (leaf 0xfa1b43282d) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x85)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1d639c718c3)) (.fork (leaf 0x16224446889) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xb8d6a236)) (leaf 0x17e2dc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ee37c6b897)) (.fork (leaf 0xfe1ec3985b) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xde1ac2784b)) (.fork (leaf 0x15e29c4782f) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13de74282))) (.fork (.fork (leaf 0xda1a432863) (leaf 0xd7da8248)) (leaf 0x1c631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1a233448851)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xca13424845) (leaf 0x13a2540e815)) (.fork (leaf 0x15e2b45588b) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1d239c728a9)) (.fork (leaf 0x114197) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x120810)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ba36c6689d)) (.fork (leaf 0x19a2b44888d) (leaf 0x114621440))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1ee39c5b8a7)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1f23d4728b5)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0xe35bf37c)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 2 4 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(inc h 11 3 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(prev h 14 5 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x19a3144684d)) (.fork (leaf 0xfa1b435865) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x2023f47d8ed)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x11218f) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0xb4d62234)) (leaf 0x1722dc59837)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1021e43b875) (leaf 0x106605262))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1722d41c835)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1ba2744d81d) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xd619431823) (leaf 0xd45a1246)) (leaf 0x2023045f8b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1a233c64851)) (.fork (leaf 0xee1d439853) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1622a452889) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x11f80e)) (leaf 0x1f62ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1f23646a899)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x11161b434))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x14227c4e89b)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x2023c4748b1)) (.fork (leaf 0x17e27c4781f) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0xe0dba24c)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(inc h 1 3 (by decide))⟩,(up h 91 [92, 89, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 10 3 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 13 7 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1be33c4784f)) (.fork (leaf 0xde1ac3382f) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x6a054)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1da3a472865)) (.fork (leaf 0x1a62cc49883) (leaf 0x126645274))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xbdd742e6)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1c23646b8d5)) (.fork (leaf 0x14622c41803) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xee1cc33863)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1e23bc738cf)) (.fork (leaf 0x17e2844f897) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0xdbdb024a)) (leaf 0x1aa334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1e635c69853)) (.fork (leaf 0xfa1d439835) (leaf 0x130830))) (.fork (.fork (leaf 0xa212423809) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1d62bc558a3) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1d239c64869)) (.fork (leaf 0x13e2744d893) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x121892)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1fa3746689d)) (.fork (leaf 0x19e2444788b) (leaf 0x11762726c))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1ee39c6b8c7)) (leaf 0x1ea2e45a8b3))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1c22844f899) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xf21a432849) (leaf 0xe65c5250)) (leaf 0x1d633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 3 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(inc h 12 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 90 [89, 92, 122] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 15 4 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ba3346584d)) (.fork (leaf 0x1d61b43582b) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1822844e891) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x19e2bc4788b) (leaf 0x1378be))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1de3ac738e3)) (leaf 0x1ea2d459835)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xfa1d432835) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xd214424809) (leaf 0x7e0dc17827)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1f63b4758cb)) (.fork (leaf 0x1762744d88b) (leaf 0x13766727e))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x122814)) (leaf 0x1fe2fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xde19c2782f) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1aa2744a893) (leaf 0x12964b276))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0xc0d7a2f2)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1c23646b899)) (.fork (leaf 0x15224444809) (leaf 0x10e615266))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x1ba3344e88d)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1de3ac678af)) (.fork (leaf 0x1be2fc5089f) (leaf 0x143856))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0xdd5b324a)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(prev h 4 6 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(inc h 12 7 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1a233c6584f)) (.fork (leaf 0xe21b43282d) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x20238460881)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1d6394718a3)) (.fork (leaf 0x1a224447889) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xe615429843) (leaf 0xb7d68236)) (leaf 0x17e2dc53897)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ee35c69897)) (.fork (leaf 0xfa1ec3585b) (leaf 0x10960b264))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xba16c2684b)) (.fork (leaf 0x17e2bc5388f) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1ba2744681d) (leaf 0x141852))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x124818)) (leaf 0x18e31461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1e2344668c9)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x12f82e))) (.fork (.fork (leaf 0xca12422843) (leaf 0xde13c1780f)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1f23a4738e5)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xc7d8830e)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x15a2744888d) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x17e2dc578a7)) (leaf 0x360300588ae1582a048030))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1458da))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0xe2dbe37a)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 2 2 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 6 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(low h 88 [87, 86, 84, 96, 72, 24] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(prev h 14 4 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ba3346284d)) (.fork (leaf 0xe21b435865) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x10ea1b)) (.fork (leaf 0x15629c51883) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x2023846f8a1)) (.fork (leaf 0x10d18f) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x11a804)) (leaf 0x1ea2d452835)))) (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xee1cc33837) (leaf 0x105e04262))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xea1cc1a833)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0xde0bc15827) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1ba2744d88d) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x123816)) (leaf 0x1141bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1c2344678c9)) (.fork (leaf 0x1021c436851) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x10413f) (leaf 0x15222414809)) (.fork (leaf 0x1722a453889) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1ae2644b893) (leaf 0x12d653278))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xc4581300)) (leaf 0x1f62fc5d8ab)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1c23646a899)) (.fork (leaf 0x15623c45883) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1be35c4f897)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x2023c4768b1)) (.fork (leaf 0x1be27c4b81f) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xe05b924c)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 55] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 10 0 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 5 6 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 13 6 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x19e32c4784f)) (.fork (leaf 0xe21bc2782f) (leaf 0x12c828))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x5d03a)) (.fork (leaf 0x15e2a4538a3) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1da3a4728c5)) (.fork (leaf 0x16625449883) (leaf 0x125643484))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xbcd722e2)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1338b6))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xd219c32863)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1e23bc758e7)) (.fork (leaf 0x14227c4d897) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x12589a)) (leaf 0x1aa334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1b635c698c3)) (.fork (leaf 0xf21d439835) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1d62b45588b) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1b22e44c889) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xcbd9031e)) (leaf 0x17a2b44e83d)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1fa3746a89d)) (.fork (leaf 0x10f18d) (leaf 0x1368bc))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1be35c678c7)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x3e83f07c0f51e43906a074)) (.fork (leaf 0x14227c4e821) (leaf 0x1468dc))) (.fork (.fork (leaf 0xe21a432829) (leaf 0x1288a0)) (leaf 0x1d633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 3 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 7 7 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(low h 122 [121, 124, 126, 114, 106, 58] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ba3446684d)) (.fork (leaf 0x1d61bc3582b) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1c22844e821) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1be35c4f85f)) (.fork (leaf 0x19e2bc4780f) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xb1d5c2b6)) (leaf 0x1ea2e45a835)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1ea3746a8c5)) (.fork (leaf 0xf21dc39867) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xde1ac1782b)) (.fork (leaf 0x1da2b45282d) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1f63bc7586b)) (.fork (leaf 0x17627c4d88b) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xd1d9c244)) (leaf 0x1fe2fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1c2344678cd)) (.fork (leaf 0x10a16f) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x14620c11803)) (.fork (leaf 0x1111a7) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xc2d7e23c)) (leaf 0x1f62fc5e8bb)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1f23646b899)) (.fork (leaf 0x1922a444809) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1de33c5788f)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x114a27)) (.fork (leaf 0x1be27c4d88f) (leaf 0x145e84506))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xdf5b724c)) (leaf 0x1ce33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 0 4 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 9 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 5 3 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 13 4 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1a233c4784f)) (.fork (leaf 0x1da1b43284d) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x87)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1d639c71863)) (.fork (leaf 0x16228448889) (leaf 0x13a844))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xb9d6c236)) (leaf 0x16e29c4b837)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1f61ec3985b) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0xba16c2a853)) (.fork (leaf 0x1de2bc4782f) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1da3ac5686d)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1ca1a432863) (leaf 0xd8daa248)) (leaf 0x1c631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ae354698c3)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1762b4558a3) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1722644b889) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xc9d8c240)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1c23746a89d)) (.fork (leaf 0x15a2744680d) (leaf 0x114e22442))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1f63ac5d8ab)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x14227c4e899) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0xe3dc037e)) (leaf 0x1d633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 2 6 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 114] (by decide)),(inc h 11 5 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 7 3 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(prev h 14 6 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1da3344684d)) (.fork (leaf 0xda1ac3282d) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x2023fc60881)) (.fork (leaf 0x16a2a4528a3) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1e639c728e3)) (.fork (leaf 0x11518f) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xb615429843) (leaf 0xb5d64234)) (leaf 0x1ee2fc5c8b7)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1021e434859) (leaf 0x107607262))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x20230440841)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1ba2844e88d) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xe619431823) (leaf 0xd55a3246)) (leaf 0x2023045f8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1c234467851)) (.fork (leaf 0xea1cc29833) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x13a2340e80d)) (.fork (leaf 0x1d22a452889) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1ae27c4b893) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xc658523e)) (leaf 0x1f62ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1be3746d85b)) (.fork (leaf 0x15a2444688b) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x17e2ec4f89b)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x12781e)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 1 5 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 10 5 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 6 3 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xfe1bc3582f) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x2102202402803004)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1d239462865)) (.fork (leaf 0x13a2644a893) (leaf 0x13b846))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x11d88a)) (leaf 0x1f22e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1f23646b8d5)) (.fork (leaf 0x14624c41803) (leaf 0x10d613266))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x2023e440879)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1e23bc678af)) (.fork (leaf 0x14227c4b81f) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xdc5b124a)) (leaf 0x1ca354668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1111d3)) (.fork (leaf 0xea1cc32835) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xa212422809) (leaf 0x14227c1081f)) (.fork (leaf 0x1d62ec578ab) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1f63bc768eb)) (.fork (leaf 0x17627c4e89b) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xcdd94242)) (leaf 0x1822fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x19e27c4888f) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1f63ac6d8cb)) (leaf 0x16a2cc52895))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1c22844f891) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0xe6dc6250)) (leaf 0x1d636c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 12 5 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(bitC h 40 1 2 (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 8 4 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 15 5 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x64052410182021a5219bc84f10a22922198c5ab15b616a2193ca330d2a2bb4349431f8f9a20fa182ca3d039a0c12184c15902f90c1e4208afd107d0b0e1618a3a860b11fc237430394661dac33a82fe860311ac51e42ff946613b44d6869485170a44145816485e728d40a9843b03490a5614e829485e31b5c36e82c085df28d432286b085db064431186710c350bae45a8afb11650ba64fe887111590b9e45f89fb115d0b76429884d02f90b6e3fe89c1107d0b264fe8a3c858322f416042c786d60d44162c32b065a0592161c143112e0b06460817c852b0a540b242bf892e027c10542bd946a1ae457486b285772a6c38c42b993ea279423742b790de21cc0b342b5842a2a2c10841439476224c0a1889685670c8c18f816485630ca41938164855f0bd417d817a854f3aac75d4207840e34b2150c2071a550a261038d28850f081c6934285840e34920ecc1d918850a0e0ec8c408503076461f427f83b230f213ec1d91875077e0ef8c3484f7077c619427983be30c213ac1df185d09ce0ef8c2c83c7078c60b426383c63052130c1e31825097e0f18c1084bb078c607425b8016301a12cc2011761094e1008bae849f08045d6424d84022eaa124c1e1171d07ce0f98b7e848f07cc5be41f783ee2dc2101c1f716dd07765b0820303ba2d4a121c203169d028e51680a2812728a404942418fa6255a119c36306a1089e31f86b684471af4314869a842f17f42ff8a48841334fc3ea8d40840f34840008d22834b069451a417f82fe1a72017c2cb005e0b4a0fdca330d362b1434c41f1970e2e24048c553012228ea0f1cc0b032230320efcc291856055632581551469076e60c8a831835076661b819f1871071e2c58a3681d72fdc5fa8a7d179502fe5ef80ea8017002c5f88bdf0386002c0ff820117e202fc5d08bb11786002c10081e117e202fc5f98bd717b22f2c5df8baf040e2e7a0e1cbb514f62eda05fcbdf172e29c45cc400b841202fc1008bb303fe2e940fd8b9503e62e140ec81c703b6077c0f181c300163ae475b8b148017002c59141c383862cc20f1c1e31675077e0ef8b4883b7076c5ac41c7838e2da20ecc1f116ed02fe10081ff03c207cc0fb8bc717922edc5d88ba117462e645c88b7f16e2085c0ee81d916a22d4c5a68b41017e2cfa10bcb6116ba1732104c20103fe07845ed8bdd179608145e18bb11746081e5c78b8714d62e22102cbcb176a29dc5db420384062cf40c08b3e840707645a04201974e06745d441ff83c207ec5c941e183fe08040f081dd03b22d8c5b28b5d16a22d4c5a68b4101722cfa100c1f716e507fe0f98b8083f707ec0fb81f116e907ee0f98b8283ef2dac0018b6c83e72de40c58b7a83e3071c0f08b66838f076c0e38b5683b7077c0ed8b4683bf078c0ef8b3883c7078c0f88eb71d6a2c4a0f8c00b1641078e0e18b2e83c3071c0ee8b54838f076c0e38b4483b7077c0ed8b3683bf077c0f08eb51d662c420f0c00b163d077e0e18b2c83bb071c0ec8b42838f076c0e38b3483b7076c0ee8eb31d622c3a0eec00b1639076e0e18b2a83b3071c59981d903b63abc7568b0a83b7002c58c41d983862c9a0e3c1c703b23ac47578b0c83b3002c58d41c79652070e5168b24801728a458b400980122b0c00541bf80122b0400541b980122afc00541ab80122af400541a980122ad4005400780122a7c0054005800a2964003419f800a295c003419d800a29540034003800a294c00340018002294400141918002293c001418b8002293400141818002292c001417d945e28ac522417b945a28a45214167945628bc5204165945228b451f41639412002a0b0ca070015057e4ee800a82bb2764005415b93ae002a0acc7e9000d055e3f3800682971f9400341498fc6001a0a1c7e1000d04fe3ef800682631f74003412f8fb6001a094c7d9000d049e3eb8006824b1ec400141238f5e000a08ec7a90005046e3ce800a8233199400341178cc6001a08ac661000d044e32f80068223196c003410f8cb2001a086c657000d042e32a8006820b186400141038c2e000a080c615000503fe2bb800681fb15d400340fb8ae2001a07bc56f000d03d62b6800681e314ec00140ed8a72000a074c533000d0396298800681c714bc00340e18a5a001a06fc52b000d0376294800681b7149c00340d98a4a001a06bc523000d03562908006819f135400140bf89a6000a05cc4d1000502de00384cf000902d600384cd000902ce00384cb000902c600384c9000902be00384c7000902b600384c5000902ae00184c3000102a600184c10001029e00184bf0001028600184bd0001026600184bb0001020e00184b9000101f625a800880f7115c004407988a6002203bc451001101d61c7800880e70e340044071850e0012037c283000901b6140800480d709fc002406982c60012033c15d00090196094800080c702e40024061816a001202fc0b300090156057800480a702ac0024051814e0012027c07d000100ce03b8000806301cc002402f80da0012016c069000900ae0328004805300c40004027805e0002012c0270001008e0028025000d00860028023000d007e0028021000d0076002801f000d006e002801d000d005e002801b000d005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x243c46f83548a170dac213447394661b0428540bd831602f404f807e88ab06042684147828e11ca229c96512ce115422944458b0a11121c6c18b071911be4d089b71335088e1118a3284ab081412a41898b5a2b442d941879466061c540818888d728f42378ab308d504060808a328177067405d45a78d6628d22cec46f1479119e2338a3c88e311c451e459b8d6a28d22cbc6b71469165634e8a3286670ccc51d459380021eca0d5c1ab13bd06e60dc8a0a896700143f541bf837e12ca2bcc19d0af1162e44c8a3a8b03225451d40a38aca028a132c00104c915ee44b8a3a8aef06a448d4575832204aa19ac33514750ce619c8a3a8ae7062c03f419f830200d20b4c19f02d111660d58458834f069c51a418d831a28ca0c1c183146515c60c48a328a7f064430d44b78d3228ca234c69b1465098634a8a32849f11a451e41f7831614f20e1c761146d002600484b6818709840618bff17ea2fdc2fb40c38a7e093c5ef81c3049e2f7c29f80c303ee2f445dc824d0a3207c412382030a4e090c5a58a5f1699070e5e58bcf038607da061cbb501862eda2b7cdd5087a375a0c2c185146515b606580c902c915ae3b485510b5d0dc61b888e706a515a637182c081270244049456798f61b1463e455387360592113ca350d7a089a2a2ca35057a12fc360817c8a4f149c5af424f849e2fa21b0c3611d0515061b08e808a7f093c5f541f183e22e2a28cc519173500c602180310599106610e821b02f609ac20c82d28a7739944e28e668a73364c17e8d948a6f332c39d8ccc8a6b37544618dd680d70b2c03582cc8a671b4c0e2817d000a05ea298cd07040a3412297ccd919b6332c6668cbf153a32da296cd9310aa3652295c34f14ea0d62294c2d314ba0b3a26dc355154e0d3a1d7c8bf1176292212dc2190425094e220816f08290926338867702cd081651b87908403158c2f041ff875e28f20f1ca350c92111a0f0c1410895077e342868702cd076e1cb841d079907660c084da817f1a0c33d81668017076c29481d903be07cc61381e304a6092400581e103fe08046038bf518122ed410280bf176e2fdc2c98b88817f2e3c5d180bf176e2fdc5cc85b6817f2ec45cf8baf178a2f5c05f8bec849309245df825b01d62f4a129c25b01d6094c5eb8bef00163022294c51b18a1076e6328c630a52314c0ed8c548a5307cc611827b0506098e28d8c4e83e7098c294824f17de07cc1298bd88a5330141278be917be300c5fb8a7f17e9093e0f98bd517a608140fbc1dd177507ce0ee82491781077612785290a5607cc0fb852703b914ae0f88b8c8a5314645ce452796b614345ae45259a26001c68a45239a9a00146a745219ab60a6c6ae451f9c02243c70144819cba10bc72f436186c239fc2408e7c86c30d8451e451d9d3606fc74e42599d460024752425384922f1412c851903fe2e82124c2530a3a07c4124451d8a322e7a28dcc45146e1a246234519972e15945cc451797ea2fdc305860502f914566c68d9f1b42364c6ca8d87155a35f2289c4e10b5514460be850f833a05ea285c4e70d3913de31f86b489bf000414984de89eb055c0be44d790ae135a279c9b91342266a26fc26904c913664bd8960884f0db41b184270b5d135e42e817c89ab269c4cd44d386d61312268c57d09c2136a267c1550aca1cbc10544cd8fde132e4d2899a899328d44e382ef09921f3c26344c9892620fa263c2ef02cd13163fc87fd06a1130e51a86b3097e03a40be44c1912228ea25fca35088e042c35944bd86320c3c0bd44bb80860c64166446d88da28f225cc925124e059a25ac697146512ae2f28487095317c40be44198432086c10f817b0616106452344a78392072c0b244a185a600bc1ea83cd00e201a40bd449f8fa622da24ec045146505460a8820a8833106418682d28937072c03f44938fee1fec0b3448f87520e9c0b2448b9476225c57a8898890f179407a85e0890b0abc1664479912628ea184c8b7061222b2239c21b0425117e10e817a88af26b44d7826d0595115630386091491114e4b5896712ca25a40be86010c062922228ce4312da3912225c1e914d207b2223c6b1146911162a385aa868728dc3b5834286c339f473f836113ce28ea221c6b715961ad221ec8d3119a05f21a1ca370cd215fc3c48342886f1224199443592de25d4524442b925a24ac0b344278a9a28ea20dcc81192d1046665822119990ffe56685ea87fb1f441fdc8b715ae22c21fcca370cd21d821fbc89b14750fd61cb830487e31f4c4e4830687df17cc36b87a48207256c57c895e8203040c08043ed8c8a255a1f3c86507cd0fae73681ab1cdd0c2607d830887d3390c722897b12fa05f21f3c5f512350f960be87bb11350f8e48282ea87c32bc44f043df86a62abc1a743dd8cda266a1edcdb11b850f6670681a91c1d0ef674483bc878f2ac423743c1872e11a21a4c3491d250ef61a48e908777259c4b28a4887730e541be43af88e22a5c23343ad8bce2b2c2f4439194661dac33a838f94661a5c0888694871b15ec29e43898906073423643858de2186a1c0c48308d90df651e849706090dbe35f86c314910d9672183f31c890d8673e848b1cfd0d764248acf108d0d364678a4886933a340dc8e8e868f2acc1ab433f8a120cfa1a1caf10ec10cfe3c4857f0bc1029650a8a368033)) (q (ReplayFast.packedGroup 6 0x164a0decc7b037a31f20eec56718d20a12075c1dd01d6080a3cccd711b0d1b6e63d86db18f906d663d81b518f91e5e16083fb05d61f2c2ad817c8f2b306c0a08c188f2328d431f895f022e165a3c6c8c10ab622ca3c3ce291c711cde39b8a348eff31ec3698c7c8ef3328c6554773827a079a3b0c13d07a51d7e3db85928e970a9414f81648e87210c57b88448e8313fc421473f9b6e36ea39ecc7b0d9631f239dcd2f04de34c239cc8b701f622b239bc6491386078c06c859688b314fc0b341bb83761162399cdcd1bbd020604085728e5f02c405680db09851cb602d867a84ef09dc132472b8f8e22dc0a588488e530b740be87c710911c9e1b383508e4b098406f84688e4726844d58a488e432b8c25a471f9386078a38ece2d0e3738ec72547178fa6270442447158c0a147c1a4854104c60ef412c470f8e6e05f2386c35515520d4237fccab197d1bf628089c710891bbe2a481f687e314241f846e989ca059a373c2c102fa1f1c45b46e58bd62b5c2f243e594760b0c160854f07c91b862f7855b0bcd1b7e241824e8dbb107c12946d794761efc4f984788dab157c0fb443388661052367c8f509da15443ba85aa8d8b13f42d380e30bc91ae651d817d0582153c2c546b790c2217c52446b58bde152c2d7442786d617bc21346b38ece0fe2358c0c5018e0592357c3b7078a11c2355c20f150e0842353c1670d460762352c4e303b11a8e33e867902cd1a860b881648d3f114c34684e703111a7651a89bf0d86169a34dc83f108604a426146998ce619bc0b3469789ca07620a7c133029e15d234ac13302d615d2349c2cd15420b42348c54d0bde16ba347c9211246059a346c96912d605f22aac5550a791a2651981b10086061a2ddc297018e16ea2a9c3990aa519ee01c80c702da067a338ca3b090602241994389871228f2333c1d703aa0592332c03d0bf9198e0a6857487470e941d181648cc328cc216813d0cbf060c54681848cbb06b40d8817a8bff023c19945fd84da10b416545bd946608e409981848b7700ec0bb819e8a8716340fb42a985520aac0b245338f9a164a298ce271c6d0a1e70e8df9050d149e6ec8de88a4b36e46e445239b2e36aa290cd6d1b0514766b68d888a371494290451199a23392258ccd119d50a2e1458cba8903329c65d43ef994e330213ec27d192d016602c8c7287d7316463943e780b231b2142cc5918d909d612385311b31091e10485231b090826104824704ea0a1469b4209841235ba123c3e7048e17fc67e43e787ce17f467343e787ce16f466943e7851616ec65e428b8516150c654428b84fa149c64c427d84ba146c641425d80b209f4637405984e6097462d4035801e00340c08059051600d20d4c8f103520f9a1c5c773000e0fba18cc31910b6218c1878510870b1b2c0e08532863b19e449181910c8a189c1c2427b87160c7204bc38b012d095e258825683bb077413d420383ba2f94101851d17f909ce0ee827309022f9a1b0c3eb06c1182e1f5860a8c0b1814305465b9c82394232cce3f1ca1195e7208e4e8cab38fc72746539c4638ca328ce231c61193e6f882a08c9b374c6f2464b9ba23792321cdd31bc518f66e88de28c7336c46e246359b66370a319cd8f1b4518c66c88da28c4336446d2461d850235e2103ccf1040d186e67982068c33332466e4617998e337230accc919bd184e64f8cb28017002c64742838016323213dcbe504e5077613d81dd177909ee5dc8bd084b33a5412c42639d2a3a62061c0c318ed090e0618c748017030c0058c7883e7090c62e40c38c26098c141827b018607cc612461384863182308c24318bd096674b825886933a2c1a443619cf60d82305ce7906c1150673b854087d7396c1f546059cb20faa28cce570a31147e72a8518854337fc15042899bfa0a221eccdfb07b2147c70343d987b2384a298cd810a4708246b542819a7a0a0213fcd3b04fd09e669c82788a4334d413a4209850a14842918d330412350a291c5231aa114862908d5e840f340c103425f9a02097a126ccff0499149667d8246850b17fc142852519f214c468445258a4a345a2ffcce30bfb333c2deccb90b7732942a1cc950a4f31fc28dcc6b04fb097462b427397f6080a12ec51d0a3609f41398c1d17f2097228dc51b189114765f1848197722f320f8cb4d03e10a9e5a581f084b30a9c12c851d1d41096612c8ea8854f0a9c240851d1d3d120612c8ea687d70fac73584811cc50fae1f58e728a33146473484811cc114661f58e7085430a8428f8e0a85430f6470b42898512147c704428987b23852143c2870a3e3812143c3d91c210a0614082870412352a143c5231ab10a062908d6684ff09fc14082091a910a062918d5684ff14846b2427984f209fc1048d4684ff148c6aa42798a42358a13ac27504f208246a242798a46354a13ac5211ac1081e10382750a62344213ac5251a3d097e150825f0a62343a12fc5251a390936144824d0a623432126c5251a35091e14382470a62342a123c5251a31090e12182810186308413c42438a363132101c20304fe09d412f8c1e8407146c62541f1849a14640f882470406090c29344d18492124c0b3850509a1127e24c849e8937062c04f849a825706440ba814d025513663e484d88a7b062c2a1853c89ef28d435e84f680ff062c042807e8b6f) (q (ReplayFast.packedGroup 6 0xfdc72246a58b0e1a92472c4ad0e4f0c8439348ad942228da0f2ca9503c91f7e51987670fbd0fd61fa8a3c836716342c78166835f06cc0d78a4683ef151c0fb40bb915a2c044574061921e240c1ac405591ca0a6c1a8405180aa018402880ba805f0d8c136802e926f36fc7258dcd1c76377c1448894926b31541f58a33190a321c0da8c67050924ce1b6857a8c2b0a3430a4931946a02fc22348c78f0a15fc2f346539466139c329434d918e0d32494c9c30e5619b435d492794661af43158468923724144878352913f19244e18956911701240ec48618f7a1c52329c0d91051115605084548c330da4523461586c60d622d8c54d0bde16c222ac24908a90a9e30c8615199633346618a9d196d0a86153865284f30a84329424d849a09e2121c24319111cee0618c8a8ca72184329428190c238ba13fc27f0e760a046bd484784fe35da3bbc27f1ae905fe277817e847b08f43bb8a328ddf029c37744b9815212e22ffca3b091217fa327ca370f12193a3f6c0af108d1f3e3f687ce906b15fc3be85f30bc91ace3598a368a871bcc2a48542829f05ac0a7457d8fea15f23d7c503113d0fde201888a829720d451d413f827e28ec0a583f70f5d246637886230cde14fa1f5c51b07d5245e2148425148d245651e848f049d244e2478264851337b414449118a12111a485c92f1252093a47eca35138612fa47cc8730abe0baa02dc05b033d23c627684ef059523ae51984e10fbd239e313853e8afb140c2be48df8bf605f225cc0a110de1f4425c47ab946a1eac3d2438d8a8e0e3246ec8ef0aed1eae3e687aa91b71f2c39b817c8f831f040b348d9873a0e7c0b248d789ba07621adc37f06b51f0605380990dda1f02328c2a70ca10c5e6b48d7086270c4c18b8a4684fb097413e841b036a319a1a0c3410a6a28ea028c05100a607aa432cddb07b321946f583d880c7008400b845f013a1aaa030c05f00c607aa02ac05500c207aa467c5af158a16c2395c6c10e5515a663d8c7d0db615a2465c6f90dee059a454c11702f9164e2b288a8868337541a08dd6862f364c18b8d94897312e43dc8592862736541898d928a4f364c5568d94850f149c14348c38a12210a459c7d305b509064e082408ddf0adc37748ab997e33523f3ca3309da1f9a38ec8610e3906c6725851e831f00fc0d8818e88bf086c22f48a9843a02ea43cca3d092e0734235487790ee21e40b348a380760b2a335c5070cd6228627081d8913f19ac22a489d8266063a3a4cccb0e92333244dc41d0909106620e8418911710040bd897b11152266035803102f5225e6ef8e4b1bda38ec144889590c238b2449c54d02f922464b08ae912b5223e3b58133146522363b485510b551066349804108311216147848483cf04dc0f3488b800605f2444c7d10b25220e1098a6f041d1e8611c81e680f704dc1e6407580ea01ec52347819afa366c6ce852d1ad21482219ca350f021e8220bc4170865071663d8c7d038207140bd44a98bde12a243fc26d083a0b2a43ec5e515aa17a2435c5090bc91f7e519862f134e09821e0ca3d08fa0f022c1c5830b5d0ace15987268f3b163c33985050d2d1e5624183328e2b28ec1fb85808a7714ec3ce464f8afe070a0f9c79518d228d45198c55036a07cc6388c848c2314ec38a42a78fbe193a143c2a70fbe0a1a1ecc7df07b1146e3ca861084131cec28d41f18f2a1cec0f882091b1109e639d827884ff1cec13f461d8e761872121c795048521a63ca81f280b307c43ca805881871e5406142478f2a1cec0f8824685171e540f8828a84eb07c43ca873b04ea36aa1f3c1f10f2a0f9a13ec79503e209f212ec79503e20972139c79503e209ca075c79503e203aa309c00b0c25181629d860486c314ec1b0460b8a76182a28cc53b0a31147e29d851e8ca70a9c3294651854e1942144c7df05110a863ef8df3054121961538e1e90c30a9c71046838b0a161c0b3457d8afa1a0c352485588223362423c0b109fa12aa40dca3308e6139c360881a8e931d343a4817c907b05f434687c912b91f3e3e7875e906b1604579857a905328cc2ca881b95ca12d2330ca33008a08e433048199b260c646ca480180761a4a3ffc509139220fa3fec293053205923f5cbf70bee2fd23f4ca3309c21f9e3ba826085f307c43ca825d083609f42b38c6885ef0bdc17c8a4683df022c10e81ee8fcb1fb43f881668fc70d64386829f0d611f762578a3d142228da141c7ef1335002e3ca82830fc6319c3f087dd00151f8e121800a8fc306d462942a79c3224bc70d41f18fc207c427782a68fc328cc153804903e11f7e6fb83751be91f760f980c2887310e420a47db8ace31523ecca330072107c0c2c13d03091f5e094814b116917ee2fd895e8f87052c09488ae8e3f1c7c51a47c182ce10ac32382ec8f6700e40cf47b18be617d452443f795a20fda3d7c14b027e16023d6c17d09fe12aa3d5ca35138e142405f869a8f5317bc2ac85e6809b00dc026819e887710ec20a43318eea13b419847a78fa6258a0aec9b702ba25823d2c9c70a1220fa1bac37511f228ea3d1c03d033d17ee09889568bf317ec2fc8a48844728cc35e862904462b242ca408181360202395c6bd02f903ee456872b116e03ec0be47a18d7e169a3cfc56311591e7671e865b0e2a1e6e7258e4d06ca38d471c42038f6a) (ReplayFast.packedGroup 6 0x235c0b341038d1a258408187c90c8205f253fc909146a14242f080ed14df124c5374a7d826615d253dc4a90b5d29e6500824094ef035c07185a694eb190408146df947a0c8436f4a73833a05f2538c18900922932537ca350a12242424387aa949b288452685ae809700dc02545c78b8612a42e388fc94db035c2d44a6b92e625e4524495792ae059a534c845159a2122511c85b02f90f5e1eb8a3691171f4c44549f5886a12ca445c9090e77158c50080ba8a83039437e43bd8a0e222a03cc541077901ce03c80728c6b01e431a40738c32291c03983588c6b1864523807306a511d651e8475092216722fdc48d13e60f321ebca1107ad0c961928a230c6914ee511853a84fb17ec4fa827c840f0c94511820685f317ec4fa82f88c23288c3084523864a148a0f8c5fb13ea1cec0f84639864a18e21edc32507b501664fa8058851727d42fd828a87cf27d41f340eb93ea03aa20dc5fb0835184e2fd8612801717ec0058c9f19690d265118348877b288c1de4a67864a36b2532c5fb1939298e2fd8c9a94370c946d744f189e2286c16944f191ea13c42d546d791ea1b5a527c7690ad6293c0c44a5f921213fc39449578856191c4ab4a5d9212141441f4a5b9402247452cc7d312c1012e025819e88e328f42388a99049d290e50180ba87af28f42048405081627041be83f5027a11fc51f8a0307ae24743e98a4294af15fc25485b494ab0d4453c835894370dd450d4a538c7e25ac4af4735806a0b12387c7350e1d29462a887690afe12a42d9856b149f0124526c3750595292e09a8574948b280444f4035807a032c01a4a4392da2582520c03d00ad28fe09e847f079928e648487a484eb15b41a741198afe242437087ac821b043408c895c848f17ec19289f5048e148c514827494632764359469b8a12121c34d4a2f946a14244e385a6896312c41264a2d82aa111a515c2af0d2504b60968574945335f42934a239d0a280c74343259b4e0c946d388751b510c9651d83251b5114be662852e944316bc56385b2943304d4331485594761eec4f045fb9922073c64943c1996e330c42a435d947a11f4190824e825f28f42568321078103c609780f113861f2c094835c8087010c166459f8bca167c0ec435d8132124c4f5412f824e0d74078812f1432059c08289c30bf5286651d886f0e29276e487852a926f28f44ed8466910b0f5454283d09103391c6e58e391bb624da1abc36b06ad160e1c2818286bb0d745788a3686bb28dc3ee87cb112228f41368a2106c611f4190896f12ea04a40e7824f073e0e741ae86b10b0602443e58891147a0e741cf8a1906c6270c2fd810512de25d407881c70d6200cc3fe88d9141206040b38a0f0ea2049438e8a230b5e16cc5638a268b070ccc50488851102283c3a8871d0b050d7626d83510e1a243c14d835c94331f2c4488a29143228f2514caf1146d1216021848481e304bc0784a2784da236401282ca944b225471d4a19816a02c4346897b083a2862511c9c3085e266c336842d146528865098a36943f26b41ee41db84da076a350c1730d4103c63e580f0943b1444104404989de01245194a1b809216aa094c12902ae224250cc47d04da0e5c1ea4225999608946664a179946104465588aa942b11fc0f64a0b827a282a0acc39708fe1d82097c12f02b22242505c23903dd28263e5889102b20fea503c37f01820d4a1abc37f01820d5a502c4930e8527e609b812a84bb27d45ef87eb04b927de22f821484e709cc4facbb5038e2eda093c127029222424f5c5091212212a4f3c7771b15278651d88f50aa213024efc47d072e0f0454c84708ec3107c3b040f181e203b445849dd8fe61fd40b349db957211b24ecc6f10de6059a115c2af04560bda4ebca3b09822c0c2c049d5827607a2139c2730fd5274e57f899a93a3270c48e899a8a7f1a1429f495f92ba2bec4af49cf82ea05dc16249cd82e605c4162402d947a0e8443c402b805a00ac167461986be18624e5cd93097a36524e2c24d19aa33a249bc3d91c510b8e324896284bf1434171883e80bf0ccc02f8338849b1cec12642078e760a9c662820719b21874676863304be0f6c3bb863d1b1619446cf86551b5e24dc30842098e7608224dfc73b04bd186e39d861a93771cec10342478e76091a13ac73b04e926e617e82d28cb719fc3c485a68a7738d41408e3b0a76196c71486111c4a114472549b586420d8c26240578196015c0cf49318932090231bc6370a7e044435d471d946e28343d846359ae2363428a86211b5e18d46df863d1b9a19446ef865505121c7430847798156029c51a8509126114de66c852f0a6e1de2371cc7b0dc631f24d9ca350a121e2425f48a99b26218c6ca447b8e4a22a423441bf88f606fa4d8c957160a25624d7c5011347218c420498d8f26192439849039c8639144be89029307165456484688edb1e3437347638ec61db452449818a021b042d34893912628ea4bfc00502f9256e395862f03f5039e04580e680d3076c20e806892ab086c0f6406980d20f524a9c55f0bc1224e44982c290c328ec45e8860929f1a343e589609297087c10c8a46928b0554109453d8aae14f24a1ca11146d181e2d88ac50d211806300860707d11cee67b823d19e9030e39d80c3127231c2061c0c3191124e663d8c7d18d22a4c63349039c86)))) (q (q (ReplayFast.packedGroup 6 0x2ad244fca010fa224ac44f4ab78f961ef42594ab58fa628e20f9c1f314c524d649a8a6294cf36745334ab18fee2762557ca3518d206d41234aad817e266a555c77d0f912aa6022842d06d61ff416a4aa78ed21f2657781c28ddb1bb4104450f9c8639141f484030802143a098c7c9026225823a2c7450af125a64b487c912c11d0e0b58742954b00f41674aa3850238ea42fcd9310be36523dac8d906b90c3e42d830f04121b2c376c5eb0a210f4637687b487970f4455c83ca953f236426f4a719b2636544548a2290fb13fc43e497192e21ec206ec0dd0b550fde4be83f68ee315442f9877114e12a7662a8a33146a31a40da8a968f03299c29387808f531234235413182ae04c2252cced137d0ffe1d181fe86d31ea425483fe864b39d4192423b894a0da411d4a15827a285254dc0450819259e0c5849292cb32145314385870a31f22f2cd9b14cd085e4b389650f1214242f28487042e1a32185c30b12952a5e142841a952b07440e98164951f2bbc4cd4a89934a2474577899a841b2a5410648b191623912530c2891bb6298244bcd9f0c7a286c3288dbf0caa373444b4a6f883632b2530c3d90a7528b63c489108bd7106c24045598ab217aa263ca35017e131a107ca2d041d28662408a1c940b366c5338dba830f00f40c346cb98f631f40e2819d0d95225e44b861093e3001428b49a39b962192126cce90499262e20d8cad197d26165e58bdf0fd60a2a11dc23b037d26061698a6105a1249e23f813d085a23641e648df8f22237a483c42d147d23de32a88950e371c6c30848db873e23643fe8a4091631004201817a8f8b247457789c109991ede4c08a348f6b191c473476d8366059c28281d88c3f187c31d853e8e87075450c46c385ce1c8a35fc55b05d51af611f8377037d01ee23f807a8cd727c4331c9ed149116a60b385438abe150a2abc7970f1a02c40bf4545946a29bc284890912a511de24884770b39142e316894689df148429144b98f6e222221dca01146a236c44f43e3815a0b042ad83e2881f23040a5440d86d60b2a205c7bd128d10261a983df126510162498a5c87af1ed438a43d5947a0c844ef42ed8c8a0bb2094c7cb025100ae0158a370afd0df63128682864f038c2d4431b942228da18ccd930d6e365217fc4e705c317c40c4427b8f8a080a0fbc16703021342015c02b142228da0cfc9090ed905fe1138a3502fa13f42a2402b87ae28cc015876b146d04a64bd8958824f1f2442d884081d30b04175407d8f960fea015ca3d039a00aa034c6f903ed00ae2058409147a00ac197847f08e100ae205840906fa0f5c5198069146a19b420584090dbe28f420289c100560f5c5198069146a19b420584090dbe28f4202840d06ea23d447882cb00fa28cc1ba88f10cda27044d389271036247441482610d7e1b0c31280e90fa62a2416088f711de1d0c2ab8907033d03a624984b904f501f61fa847f09320f341ea84a1028205fc0ce8473064e1af40be8985058204a2015c02b0a8e153417083f508fe126412783cd07aa050409b8473058a06042158071058204a40be402b87ae28cc0348a350cda102c20486df147a1014206840f138203a41fa847f00fa126412783cd07aa050409b813b08e60bfc162802b130a01c4160858b024e05f40ce84a10a1603d43e988b085c328cc33689a7124e206c48e817d0f962a22094c7cb12f6049c09484b284f719ac0b3419f916227ec52440718c7e25f44af402b80ee28d4519826103f623c427786bd06be0d14167819f00e20b84015844d0632113c13d831a81d328cc33689a710362a7a034ca3d07ae28cc2048405081a103c205843b088203a4547837511ea23c416582d300d20f5c54b8a3280d301a4220840508121034207840b08761f4c36f8a3d146627044d3891d153209840a086250cc624244c586531345262e1608a890e860bac24f849301ea07fc12f8a050b6501a61fa847f079a01a40a0817f04c224244c589850e2e24c40858318940b16ec162474385822a242ab82ea81d311042028409081a103c205843b0fa61b7c51e83d7146627042a3854d152e28141fa847f0932093c1e683d5065a0cac0a0813702ca0604215893112c21364087817d08f6139c4c5859501d203643a14a058fa628cc4d3891d15322a2432984e70e4a12d431280e914092a2651e817d0d1a21845448960952f19d451b4a8f87ae28cc54b840508121034207840b08761f4c36f8a3d138228dc4cb8a9d1466269c25c891d151e2a6a54ec47f049e0f340a0813706060b1454e88a30b552a7e48e8a9a91470dac4514a9d91e213bc1a282cf033e242412f4a9b89160b0454cca3312d618ac4af810b03f52a5e33a8a369527284c51b4a8f9466194c273872503b220a431280e302ce151c2da4a8b94661b0427384b495131264246859c8f5b319c3d68a3481bb03742d7437b86f60d7c1a94a8791fe0eea522c37511d20d422b0c7d3148907de2b081f6950b08f40e147ad87ce1eb2541c2c10a9a122a540c37511d20d4a299c7b90a651b5e2a886d694ff284451b47db942228da3d6c41b0fb609f23d4c7a90f59051605887ac825b0514096489390c2224a369c7b908f104c60988a688d971b2c369817c8ef329fc08287788bd702d405984a90bd62b343d447ed89521fb427e88d795ae17aa27dc4fb03be) (q (ReplayFast.packedGroup 6 0x1a063408a3691a3319c51a8a3318a6159c54b43ed925a270c1f648c9919223445244b53923a2d4a5acc9c913d513c64e489b0862b0244199430d8a5213c2115c21b043a08ac186831502f512162118017003612123c5c05f09411dee3bd878b075d08d611a81ec96af191422c4b558472117c028813908950c061808a3c96a7270c4e94b3b8a3628d46348c71167514de65583c1198a14da5a8c1550c92082a57ec9c915f90d56487890506a91db6249876c844728cc33482228aab28f423f8395049d129e2aa817c8137129c22f809a94d729ac72148b99212156c45c42a9821e0b020e2c0850f41015e0b282a900ad06f647a8444824331ec63e81c51466159c51a81bd024121fe1b1887e969f1fbc4e08b4c830b061451947d9946608e43ec4a438fa6290a5a6c7d3121220fa50ccca3196e104450c4b4b921e0dfc3704b498d42108c20a4301892e0c025a3cb3700a11e8609e87a0968b0dd452a4b43826e112a564c2b71591069610281a496830b1413a44a387b618f2210c4a30841087e0e68491043e0842114c2f505f608a204dc09b0d552cfe3588350967b1b6c371817c845b1d9c3178468845308b41144b158a9e2c5258bc72b0d7527e64908b16896f1b0425b46a98d52284451e47e9952a09c2354ca11072e1aa44e782a3166a110420e84148d532cd423f847080fb0b0403e817c8bc71fa40b3405188be01440bd41fd83ea07f40f645a9839227e20dbc5e915be178a090c1b702f5047e08f812102f507ae523894b046e07aa188c3e505820c42118c2b70b5105d60bb8174834b055435481a4845b08c4116817a829f07440a74b3b83ba20a63f089648d3f139c0c480e31051074e34f84530a9a233a03fc1d300fd2ce60e781c280a3022c02848ab99561af6455824c84a7108c129442188421af20eec3eb12ca077453142018f0a080259bc21b166d25ce4b98e4284eb0dfc13a417582ea059259bc13b08952cd62578a1114792cce4f9862711ce15443b481550576084a598ccd5137d2bae4b08aeb12b918b6057862d162926964d287ef151d2cbe06f818889c7161c2714b2d8afe24c24f0cb0113c12cae6cf8638965314b46b44aa586d62952148c29115492c9e3e68a388c3f153430f44cb93ba132a368c2c10da20eba0c2c2390309279624689e508e10c963bb8324964b11fc23843f192120fc2591c7d312121ffa590c7890cf21a8c0d98952963f141c352440f8a9e103a3f6c0af0fd92c763b285ae957b28d43c48abc9637211c6c54b19963228d20f1ca350f0619f428181e288b31a8c22c449993fa12641c0435b8ada0d6a530c54d14c12c6635181670a0e1e0c0f14b178f72222258ac6eb0e1e1c62131c48d13c6093a12cc26304b12bf63248afc95b315b401a8ad8962718fc4ac4b11946e1bac3c181c2961f081408c430f9ad217945338d931b2a0c3c2904b0d94ee05f2363c6c70d922922271c8f509c6223255dc6df15760e02585c67b058d2496492853296131da43274b0781d60a12582cd9f14c92c0e190836314a90e06190838095ff287428e4afb89ae2bea454c5e514ce22a4290874914392bf650087d3136121e66e78dde857f0e5423f887883af075c15f4afb8c1215da188cad30b150c2e46088b48457252c188830a845308ac11482f6857f092c15f40698b0a01a21c2c38518f525b6721896d1c892b661bf8a1b858a136a474c4fd0b4d187e0be82c10af113ee2c3808309f50d1e47483468c3724b4378861e84ff186c13f49bb937609fa30ec61b0c390d264dd861c84c70d241314639943618e2553ca1b1b81299650d8dbe8487090c53240c3818629924dfccef137d298e6438a628f6b1ed451e49df95b228f238fc6870e3d24c65538a368a6721bc299447788ee28f23e4c9df14791d0e24b89308cb7196c51a445581061152377c0830ddd10c61cf874287a3248c1e8423b886208ea3cec7c9146d1b5e36b8a3a85171fc43ce420985160822564c42b15911c7e51a85070f061c7a57cca050a75297646c8ad88e8f29742d441b993f61d1c0dc40bd810a02f221dca0108752bde19083670e192b9e3c287c894d729ac72245238a42148c6de43df947a1b7c57383de822718ec4af81130a7d2bd651e81cd15022b42138c47f049d0996138826495e72a04520c2991481126e044849a8c8f191c53c4af183aa075c3fe4aed92be258450184ce8a7739d429d416b82da05ac0b24ae9842208540aa893086af0a341b583571566281a520c16d14810eee3b78765077522c64588e4292e725cc7224a81865a2ba2029c20b00a6084a1a3c36d068e2a02574c2c511b21d0a511ca23156d13c627882ce896333542584ae7873a15b2572c0e1031114ee6e7853a86170c2c22f453b9bbe0a2413c853b07b30f646ed8ae39b8e372a55bc2c10d1a2adc0be4ae1946a1e242a24add8b8a131a3f6c0b10fd92b6e002845e84670c841194aa78dd62a9a56cc47d056211c256ac68d12c12b4623f8acf91b2093a202c7d3080910ee3c8843a91af156c2bc438d8abe0e32255c4a911ae12aa08bc11712b11dce042847f0ee51c6e32a871a84ef09dc05d4ac993ba12e40b34ac791b211c2562c8f9098d2b0e46c8a3e94c323042c545119b96377c53043e381660f8a145c28b08221442560c90f09b52afe1908614957b140c2234ab58926) (ReplayFast.packedGroup 6 0xb745af89fb0c7e2562142ca3d06fe2afc51d85351b6a0a340e68c551ae21454532853b1b76179428e8a19142a2a7410e822108920e1420d828518ce29042188af5002a2d0218cc7d31b8e28ec6da853505ce299431e831915f12ace4848a3d039a2d342e98a43126d223e0e6888f075204aa456c4d71491169651e81cd0826273413845a3947a125c59a81cd070116666f38a13146d054608783088213125c0a840bd946e1dac2d285990b4602f459a8a36817b28f45098109017a198451a41398272274a14fc29f18aa1dac51b429f853e1da451b429f83ba22b451e8baf03e60a7c51b8273179603ac5ef85a50b32168c05eca3315661e242f6855f017a1dcc50981910ffa2cd45524ab38cfe1e242f6855f0ee606441628a410c8a24423b9c76d09262c9a14fc1dd04e62f2c4568a3d146e03ac5ef829f1566284c084429f946e2cd40ee80eb17be0dfc1398bcb115a28f451b829f03ba03ac5ef837f04e62f2c1528a130a550a7e3b98a95053e284c295477383ba09cc5e588ad147a2ebc519823d0ee62b425d7c76b146d281e2848793174d17b628485ec82130dac1468a0681cf04240734bad808a108c1b5829700d52e3e51a8c670ace2e8a516c537094922e6137840c8ce3230445c45d7945a28d217cc2f909010e965c78dd4865328ec1948670829f0e940a742db8ba6175c16d4bab86ce2cfa318c47f072a1672310c6210c6228a46c54ba98fa62d622fdc2730509162e2fd858a974f158c2f6c9090bd917ee13785fa974b150c249831e9437290450d47298fde1ca244bc7770c66362c1ed88968abb28042ae4ba398e225925d0c7fd0cbf0dac59f41c19466197c0c181c1145d083e355820e863f242418f8230973f28dc3c483f8962f28dc3c2879c8b7b14742de48a9998633621a6c34d02f916f62de88a8937b19a458b4911938e2442364c63f137a1b2435d4b798dc62de20a2c0ad028916d62a885b487a31a1448e83d116650516057814485c7270c1714b9d8d1a2baa35fc2c10d7e05f2398c5671465099e1338a328e1f284451e40db81b621222aec17d0e1e15743984b9b946a18fc55e4b99947a125c1e348d7829a1a52224c54d11ad00262248008914b229444845e78bea24042f34b978f121fb21e8c68507a12e5602485ac972728ec1368ab9144e013c5c8c03306652e3e4648dd6971b270c529495582762552274c5f109d216b2488c911146927c636d89f102412e2e50189fd0b3929361b980450bf9110620e844108291f9e2448a4c8cdf28cc33787e697131074015841484cf13b4130426584ce099246bc5ef1182235a5c3c0b5016202dc500807c970b21c443a827085db1bc449682ec83cf11fc0f344398cfe28d4129867514650e861d08438961b26cc58641118222045438c4b8382ce1f9458445bd94521792100c90904010a762de8a3282e705cc14e87a29703280c4fe893696ff28d427e86c105792c4e4be8b12897324ac25c49d3839a112a124c2490856274a5bec41d13860f725bdc405085623725bcc6db14e604825b0ca13146d23764e0849313350f76216842f07ba28ca46ac8d511b910e6211828f0871012e155804a90a70ea4162455382ca154c52545e18eaa1d742f0474190a61d0254bca3d08fa0e54180475f946a270c113464d8fca1d7a308cdbb1b9e19343288655152e18425a9c28d11650836106820a83b320fc42581d905fa2d82492c7f7124926c63368b5292f318045354959936225644bc83d290431eec4104b7794661a641304b7594060fd243fca350a12272417747ad852e21fa244c0490b650be613987ac811b1224046427d85f209f4519427184e228f2499c93316e709bc1654b578afe153447a85ef09da1dac2da461f816a02b4059861e81ff03fc3464a9182ce140c3534243848631ec061886918aa314c5488c7c96671bc45994b25964a28f204dc01501352ba604c8b568d3f1a7c5194311862228ea15ac2b515d11db60ef876c80af05d402b47e98fd228f2568cad1147918b605b862c95cf071c57344fb814213ea202c08308092c7e1cb892f1386287a584c67d163d2aee5848a3684a70a3c1294381870228f2530cabb14791cb65308a3a881f103c51d45a9942628da25cc86f097111364e0844c878f28f41e3846687c30f8451e439b873616a20e5c2a50e5902f60e580bc857f0afc51e406990e601a22a1c8730a8516de1ba85b683bb077449a4b7186c619925b7c4ad052e2c0a5b6c01d002e04825b5c023003e0482409c8131ad12c7633684d48b7b01142de49ef8be62c724f4c68d02fa1f2c448465f8cbe28ca3cfca010f3d23c61d988f08c5718ac0fd48d193d227bc52447ad8f5a2342462c9fd116d06a6462890103512da61cb86dc96cf28cc4d684ed07211a5e0ef816713ba06cc34b4b65816a17a242dc7c7060e210442d82d2929f02d405889c3129d17a6254817d0ab617a25b1ca330ed623c41304b6180920b322ffca3b04da17fa3f3ca330c461f9a043ca3b06ce021c199408d811a07a2202c9c108092cb651d848306420cca546cb2d146d069e5198239027a06145468182834b069454681a696bf24bc1cb89c105052d76500855d01752cee59d8934903728cc3b586691035244e489816496b72cd451b4a979c9638ec44a828915c637822d6c1890b6616b404883750665))) (q (ReplayFast.packedGroup 6 0x31c45318b8f18aa2c1a14fc793147a048c1ab8bdf124e1be42d08793147a048c1ab8bdf124e1be41a18d6918d2319c14f857f06e619842028b9f0afa27622d0cc7112ca298c5838c5318aa06d45c741dd94761efc4f989e10dad061630985a08247284c1b5812303ba0d0c6b48ce10f2628f459a87f11466315402288690ee61bac15680690bfe0a5c2118351139a06122ffca010fa628cc3e28405085a198423f8a350bfe24b431842ad86d628ec0478233055a2cb23f8c57f0ece048c1a18d6919c20fc4634800b0eb60a9c4dd84a507821bac58b477387de1be415383c10ee50f1e1e38a3480b3249c02c47e59b4229923e6cda1154d18e66d086388f8f367c5534621908e18823e1c8471b191dde3bb86208f4b1ddc6c64243848632ba3adc2431961002e121800a8187030c65746f9818632c21f7c0c3001509f613e83ee890309f424043eb84fa32b2139c27307d5146e139851a81d703ac1f54441851e110237bc6f90dee2c6235cca31146d19360d98a908137005c04d463781562ba218cc92b0f8505c60b8831887bb10741ee44fb813213ea29eca111479149e439853c8937032424d44d1942228da19ec011067912e60e488d68097032c02544058fe612e21c3c09908090cde43789f8863f1fc4584412383ba1e4c1a18d6909a22cec49a828b066e1bcc37889d90fca0a2c2848a3d1426271c18f812314710c7e50f829711ca0c7c51d433789a22cec49a866905161d9c3c48a3d07f2149c2c687ef138e19344e387ef0a121e241b58b3513260a5c1c388e506a21e943a088c3066e28ec19787c710160c7c31b86b88c9b10ac50f44d18ed215fc26887890f3a1bcc37887e517061f3451c44d1947a03ac5ef81f30516134437986f10eb627643e68a13135a19345bd44d18afe1da40758bdf09a21e72326c99316de21dc3268a3a89a3176c5a741dd81822f7c075851b038e1e4c51e83431ad2134459d893503ba1e241458b8f18a628c400084310d6113460608bdf01d6146c0618ce10f26134444583731479121e2438b0c914f152c52b44d1914e134243bc32f052e12b443b8aa48f27284451b45a1854e1682268c9bb09a212923b9c4a51375168651689ba899b271c26644d199620f021a1c34318aa21a406185a109a233841a445a1915a33841a444d18686315443480c3114e07cc3c9800b054e32bc5468ca286872484061824310d2146c6348c6718a603ac5ef8a3719c20d0c334857f0f121dac1a481c309a2328c309894b0dee1be450385a10ee5252e65b84110c2d134651b857f0ed61e2433489091482070c37986f109a2124c3e687a49243002c4908caf054e33841a444558ff61152488c9111469249e075851a88ab141422a4921994628dc6708349115a1e145464343946e030c12188690a3631a462a80eb17be0d0c51e8a1306ad238e65b841111510ae650182b891bf158c500898c918b09ac29448ad996e002c2088616914f002c65882a6914b28dc3c28a8c911f090c651800b195e0a9a1b9ca3b06420dca43fc7d3118921ee24a894a8cf328d433c8a350f1221fa421c5e5083620645b582088fff081415e449b8646126a3e7c98314651f0e3fb88888f170354536463195d2050431841a5946a08140aa81a48f0328d417786450b2e036446f476f883e1a8420a4753839a2cda1c3c90f11c60dac14b835281f7036c07d4251947609b4190878a801309441c3800880f70e7c03d46318c8a270c1f68963072a18c2362c6c514691d4614b82c68d8b270c17746a3802a003454a81c48c630fcc1e945ff946a272458c45538d42154a1e6c06f0799169607b868c8b3328dc3518aba87fb21bc1fe45918982275c1ba83588a4f16445cf4521808e011413045158a061e243724125924214cc09287ce81b7036c41f44d58f02179221bc87b14790c0651e847f072a0734180441b8bca299c514852086e728ec1b985fe806f00dc0b243c78f221b140be433d802a09a4493433b923a1352044ca3b011210da0d7c33d067606ba1a6c297095a105219bc807101e210a18cc3a914f90a1645388a4849b280c4fe83c6810b024404285ae82bb0cbc438824e817b28dc59a8599146e1da465b829f142e1dbc3b2876b017a2f2c139851b018632c41e0800b054e08f43a8875319c205741ea8a370e9e1d4c5098997131e16945078a3d039a1dbc3b28a3b049a223c1428a4105890a165598ad9002a0044568424d8fa6242451e8a35145e26cc3ff8b590da20dfc151872f02be0934197819f05d627ec2ad88ac849b0d3c06580c915a105764e08a13141e26fc13f824d108e18846e38bcb04e605741428a3d039a125c318415d9ca6284c50789bf04fe09344238621147a07346be815d053626443f78d69160635c46da85151b0e0f6c18c84970c610c666e38a3b0a6a18f46da8a65121228f40e683190a76157c6dd847f092617944aa8113103105766be8e53141e26fc13f824d108e18844848a3d039a057451e81cd092e18c20aec7d30e2e2c8c5a68a9d0ba613fc50c8d730a2a361c31c831909060c8424c890b048225843e1815d115e043c1a642858fa638d41bf85271ca628f40e68e75157e28ec6da853507b618f41428d690f8a1fbc712842d08fe285409e8651043a088422489030e3622541448ddf1b9a299428a8d7314322a745ac8813066e) (q (ReplayFast.packedGroup 6 0xccc048826d08fa017c19c8de7072a38d41cf839d125e002c3ad82a71ad2176c49383c10c3a32dc6db8e530ed228cc629867506362c1c73a8a0f141a1d6467084a50eee0f6c3be87eb0b8217642e8803306420d8c55f870d051a0b7c35882d080670d146be86b100662f2c3fe8a27078a0eac65f8e43130618421a2c7d306420d8c119805515e213cc5c088c9115d0b4624482d0845b009c51d847d0642134423840d5963626ea013c0d5068a0e743e9802702da2a043338b810829009e1a287d301aa28cc33a8027065e1e3c3be85d90ba213fc17382eb141a22ec16083af0e4618a4209402794661f4c1ce8a130aa22b7c2e085d10bfe2e045788667004e08b220ac5d10bfd104e36c81fa878b29bc4f883ea868b17442ec831b14860c12179cd71140d0b1e6b489e70fca260c6b84253968a16aa06ac50d0ed2154406a8759085a094c1978a8103020a6433d803d0f46035c1a285d90ba20b2c175826f05822634154c61b0461094e3e985d10bfe07345c0425188fe11c206ac0d5072a24bc5078a330cea03644e087d304a20cbc3be85d90ba213fc2a182e7116a22ec160872302262372128c7d30ba217fc0e68b80845b0d44522836b119d03565198a110cea1da44e087d3045a0cbc12888311322261c06a8305093e1d0c154881884a308b419780d91466283450786750efa17642e885050a860bac21584f3075d08b6508847f08e105ce2828230823701fc16340d9895a046c20989cf142211fc23840d581b2035425a411b942208b41cb82510236108c14b898f132e28345088a0f04a6105401583c502e611c2116c3d51475046e12889891326263c4cb875915de28345088a0f0d5a1da42868653045a046c102878505e62a6422083d5147511063e98a330c5e1da42a889f3066e102c38c852701ee178c4f08819150e290a0b9c7d3083a0a5c2868a8102e600f41a282cd0efa17642e88a6905ce1ada128c44104a20a5c1cb8b8904de26343e9898f132e28444eb832f0bb217443a384ff116a186c16049d7872e11fc2384251872e1074128498d90de0c62128c29704a106be51d826d08fa0ce402f81ae8d3329bc4c645e394661a642f142ad8e722b5207fccab0559021e04380fe81af035c4eb45db8bb62f7a50bc925046128562a18ac89087186c0be46119b6e35c46c38a070c22135442186db0411281e3e187e48b6b23d42da49f981220cca308cdb70c2127860e68b3293af03542d949238cf6199a14ac29508290ce651d826d08fa0ce2473c92311cd0cce51d826d08fa0cca194ca3b06c609b419488d90ffa2dc24eac6230c6d251e34689468fb328cc0b286a10fb121ae3c4886a8a27026405085128a2328ec6da85351b761442376ccb708221bb24dfc4ad07a9182623f8b468c0318041f4860914d526ee29c8b0491571044455498d997e260e20889c492c70bf43494795811e1e52108c2050f0608423d2cd710f4916d63b485b492b308f450a495588fa11c20c7c16f031d252e0e383f888830e5c220422394661d9c1114939946e1bd455d4251947611f41b182508257003c333812a8f3f24243cf447986ea0d8c23c49359ae61472490c41f147d1a0624087ea82f305e43408a34890f1424243886a91cb28cc0b784230d110d36211834c91af2cac45486388ecb15fc3b28aaa8567031415948c582f60abc02048c384e62e3c62a404186d60102456c21b13a9168663385a08fcb2c143f288a99452361a442c2f5118921de2bf8606908f28d43c4866902fd076e0a0862f08fa076a20cc22b08310e4e1c988848b4b24bc1ca864684e709cc4b28a63127217ea0d7c1af0cb9148e2918dca840f36dc10340ff9406206407f88ae810f169440c407f946e1ff414c82c5010e0a4c3588af114261f7450884db126e243c521856500fd021e51d826d08fa021a40cca03092e2582405c9c10fba284449b8a03092e29623fcc96b0d1a0b042a786d68fe3124424a82f6881705f4346840a8083010434947bf97be1fac1f3479392ca1f8407547098bd61f84240430b8ab60c2a36bca3b13e61602363c8bf0d8e1b42084c1d502111af651a867d157918c61ba82c28a271a0c3b58512845b08b451943c18df20f022ffc90901750f4e2fd85ea879f0f4c55083ce8b1b32dc20882ad997e2cc214fc29b06d61fe452a42259ad22c143f288191b0e2dac1128d7114de1af2091ca13024503ae075896514c624e45834123824633843c98a3d06ae2f7c493858d18d2319c2ff82ad0b1a24e43c98a3d02460d5c5ef86310f2628f409183570b1a31a4633829f19c22f7c49383ef054e26ec2528b3506d6314c62a87670cd21b5c0e581c715021c3236bcb11196e1044454463181d62592156c773055a1bac38488de8bff163449c8c6919c21e4c51e812306ae2f7c4938a3318a619a407589650ee61bac55d458d8f2628f4091835717be249c63885ff0b1a259453181b50c6116362ff829f19c21e4c51e812306ae2f7c49383ef054e26ec252852f0b1a1e4c51e812306ae33845ef89270ee61e1437587670afe1e722c6ca3318aa1632318cc53160d16360da8b0714dd0ab66708793147a048c1ab8bdf124e1dcc3c286eb166a0a341a18d6903961e74573858f0b1a0ab41638191159117fe6708793147a048c1ab8bdf124e28d42d087730dd619fc55d45a1924e) (ReplayFast.packedGroup 6 0x20a4139412192fe0482220c2891cea23da20ac36b058a0ca20c9c1931139104e27c8a1487170a9465f434d9382296a1a2c16f06990ca603f8b3e85cf290416242e581ea125c5088395060903d607a857e822f2a0449b40f5801603d408b8769080a14144ec879c84a72e044574117966a045a0fdc41b1b7505d66388792822f045c2c286f300161da43ce411782ea1d740ba86f5147a073c51d83210de203d409789dd17020d741cf839d125e284c00587690fa627040d78a8f03f628ec1908b8101ea002c3b48253022d07ee194856d068a29a452f81311022229a089c81f0225045e51d8321157e0d8c19c8333121e2d2c04880d7144210f40be85b903f5042e085811682eb002c3b4857f0f3903d607a8a11147903d63b480f50de6002c2c2879c81eb2cd407a4151996e1a6207ac0f50afe002c498410d85d6127c26740f58afe1da40058315196e0b9451d85511b6a284c6f38d691c6a284429a8e7513821f4c0a88d7d19c21e74378849301ea1da4005879d0de2124c0a887d313820b9451d8a11062a17742e9838709fe283c0b985ff14860b9c21582b704f62e0418582eb15e605f445d8a33021a19d41c583f50e462dea07acbdf0fd60e1c566850909fe283c0b9892708560adc50b86e118d20004444827b18e238941f4817d04de1d243c9810d07821dcc6e384a50eee0f6c31e865101ea06bc5c089fb065a05d47298a8f074a217c209866081eb371c4938c710f2614d471a8bcb01ea0f9c5c0832d054a32fc4e282f31b9a377c14488950e3605d4729441387161c8a0d7c7d313822584087824082eb0a5c0ba81ae854b0fac3f08a6e81eb1f4c05d89c11092035c4b0824102ae043c0be80fb01ea0adc05c85b2835f0e5c5c441518ed2002c1728a3b106e054448e853303be24744e083150d522a3c19d893b1466202c540818105490546146883b106e1f4c4e082e51476284473a85350ed2002c65b8db51426379c6b48e351c4a1aa46e38e5302a22f7c37081450a0a1424507892707d210ac63483ef151e31c421787930df20f04153861d19c21e7425286f113b21ddc15b8001111209ec1ed826f0e9218f4328871b112a0a246ef8dcd05e6271465f807b035e0dac29486b105be0d4a0d7c42f0fd615445e587710fce0fac2dc85f50d8631520a8c2e514761da40058315107620dc2a88a1306ae092c06b879d0de2054419785d30b8a14140b982eb0b5e10ac443888882a31f4c4e08b81035e02ec495886f15da054412042fb851a0bec02043c583962a021d2c3c10ee6129444b42e58ed20b94379858500161e72172c57f05ca284451e4315839e1e72172cb350fa627041908315039e11f44858b8112c21bc424982e514261bd41ae839f0016090408783291606126c3fe43298262046218ac00b0ed21e72172c9c106c6284c0058769106e0a3455f879d05be1bd4282842b05ca26fc54742e5885e09b416942a593b21e72103c2a3095a2da20d7c6f102e5069665f898280171d540054113947620741b1826d062a16aa005cb350015009e51d8363035d002e3ab800b14220afa005c00b1476009c47a855106521da45088a3d0eb2044c2188b5f073a069416282e5040d069651d8a11147a10c417287d3147614342e085d10bfe28844918b808227002c51d802711ea27043ac8a11147a1f4c3f7855106521da421881a5065e0b140c08207054a176450a8a69061624b408982dc85cb01fc128c81f1119081e286867b0b5e17020d2c2511479002e0058a1107a9002e01387c50eb2009c5088a3d078a2d7c1ca8e35142606943568c690bb6249c63887930eb60ca40da8027135a31545838a6f001633845078de713821f4c4d4899f1c4a1fbc7298a3d064239d42968dc70efa170427f83a505ca35f4534884f109a20444098a6b0e9216d410342e585ca18520d2c6ad065228f41ca892f064214340d2824114060e221e2ca11147a0c8423e847086b736dc5824345901a16dc4244329804e0ca41a28321004e11f451989ad0cea2d7c18d8470868b284451e4329946628ec27687590b6a1702129c6b115ed08b651e847d158d07ee3e588ae804f009c5088a3c822324ec5474027966a009c3c240d98afe094a013cdc7045a28ec29a86ad18d2002c2ed892718e21e4c3ad82a71ad20f0430e8ce1094a1ddc6da83db0c7a009c4f98a111cea1d645778cb71426379c06c8e53040a143408881b503f631545838a6f197e260c6b88a071b9a377c1448279065221d443082bf065a35a40da8b07124e31c43c98a6f197e260c6b88dc70a2210c454087fd148219ec4c28bcb0fd608242de4329845a28ec10280d9004e2bbc3ac811103f628ec2168329142224745068a0f039a2c94330880b076e114c52742d1830208c20fdc9c1123a27cc2a88769134e18bc19d82bb039a20c415a856514861bbc4f088dc82231f4c4e0891d13e615443b48a330ca6269c317833b03f61c6441288310222021c55b89e10a4e2372116c32106c6009c06c876905a20c843ac83290b8208b2194c9c1123a2bbc14d8af1133624ec40542d193822bbc5088a33134e18bc19d829b04da11f45b183b308e108b6190836304da11f45268b950bf9017e136847d00bd009e013878480670d8c146835a804f009c71280d90d5a31a42ed892718e21e4c116839f15260ca451d832106c6))))) (q (q (q (ReplayFast.packedGroup 6 0x1104399850f05122db400d84d30bd61794291440b8c5e269c205453f934e26c2298ce4b1b7622041d2451f96f22e8a1b0c36104e51466729851e89bf11f456743a58a320e9426f4523943a148c43243178f8e0c5c2de452d9656235c18bc52d062d134e71284d289f714140ec40d194260342272c7d30f3d0d863f08ba2836338946e5840d05120d845128e290cb221941e28dd704b2234c03c89030361137e03c825880b303ac3f0805889a738a41b044418c7a1ccc328844088270f1472582590a3e01e21b0ce2508261e6c28f807904b20d84268c659082a0d9471a44879c52104a237cd7d0c662ca43bb44658a623922140c2810cad105644a86568827225471e440d9b9e37821f7cdcd0c950fae1f7861687cf184c30b42a787de0a9a1e2ce750c090e9673a860a80f339d403c4371890e28d2188c7f914750b9645d86c68567004c15942d7942228da02fc05f14750b563ca8a3a8137003404d40a7814e18da152c58707cd09f64df8a3c84bf1d9451b411b823609f20b8c1d102e105ce3fd84fa80ab1f7402a40d581aa16e208dc27307d503460688a111479034625780d11466046c0b9412b9212290a08dc3c5039610c41b5811b082a1f8c062839d09be0b5c095417381a228cc21883730a8624243e9817306e61f4c4e08909070e28443f78a150e82186c394855b0616290c43a81cd126d05ce1b585b5008a103426986930cbe2c2c43a8548825710c42da8aa904d2197a068c12b04be0dac14682a5065603440c882c50d6220041a982de81a303441b9812b0d52097c1b5828d054a19d42a189c10fa605cc495898d11ba09bc21782cb007601ec16241738a86124c484876d02e6011c4b1884a854b04ac1b58a110e1a031406388d908fe11c212fc12b0cea1d9c4d6825f05ca10c40e58a81054a188c295836b0a42197c216839d04d2137c16b82d4854b0dcc33a853f0a8628544ee82a485cb097c4d6837302561aa4172832110ea0cb419583a5141a26b433a8767141e02cc05688c10a9e156c20782eb13da243c48084130322188c49686b104c20dc4188880508de17e43a28a488827156c2a788c1135a10143b38543142a1a5c27285c316ee1c2c2bc43a58cde26b420286750ece28442a18a150d2e0604272841311b20e3c03e8a0306090b9612f82e5073e0e7432f42e5942211fc238428393820a0a12fc28d025719d43b38dc70a7e38d41b98a111cea150c29a8de701a238946be83871212222c4e087d30856178c6b4836b02560e5c1cf839d00fe394c358841506521c9c01d880110ea11946da84d106161bc4311861b13aa246412f8a7118d22c2c629886919c231c430189491c8a0e94075896517be15a4125810c82570dcc2f1836b0fa624242a185fd10ea0cb4185860102560114172867b04be1a4a095c3730bfa18042f18611083a0cac1b589c1070e19d43b3899713122d3428685bb058a06440958231028226342908b728c230dcc0688543070e19d4308819116f608c4217898d04de01ea308c373142217f443a89090fa60c2c30085e3138219d43b382c500761344311861b0c06280c18246038dce03ec4c387248c0303441b98543070e10ac4e0867505360a5c03f899b032210bc118898d04de01ea2feca11039a09c2098c0db026205f2268c3870a8613422f1c909070e19d45088b4f135a285427f81cd08fe2d7c30d82c102ba127c23545498616097a29fca11057d097e4e0850d04be2104093849310c6210a268c23116f6263421788b8898b1da4378864e836f271c4f540f78f0a15fc2f140d1942606dc26880f701a20a3426984d101a21f7407b836b078a1c32172c431081a0592068c1b709a203dc2a4829b09a615243fd829b09a21f7417287d3138203dc0db804506d6034426289090a7e21022a4c4d10fba0b944e08b4c836f06dc3e240d189a228ec19083670a920344199454989a21f741728a1306a9016602c89648a7f21d43e9869310c6285c185861b1445134e218840d0d61075e48e899d136e2a3a07ec3db0c8503de26880f701fa031406388d881fb06dc51986750fbe270419d80cf0fee03dc49787dd09a20b940eb89a70c5e27cc4ec8767039a1c94269890910ea152430d853f0582102c086824b01f9075e2688a3b136a031406388d881ef28cc0db8a11134e1d9c31786750e4a1f7c268891d13821f7419d82e5019e1fdc4ec85d9147627cc0eb81cd0a92186c29f840b02aa153c38c82bb01ee17f4441890914851526519867513820cec3ef80cf142d075e4f9891d1466269c3b3862f0cea1c943e081d70a9218b420545fd921203f20dbc1b7095a13422fbc521059506de26886a90fa60b9448489c1132e20fa07ec54f0ab61c6407e81b683af02d458a415382a6075a2f1c4ff0be22e9a1aac363064208cc1aa8b52822f045c51e4009892a00222edc9790c0618022ecca3d0642255225ac12702f90f9e33988a0854b03d435241a58a3631c425a83e7054a06922e8c63f137917063de84c082431b6c3718120877f0efc1d9846a85ef0bdc34945bd8f8e22a43e64293852610322dccd7d163613e2206c045085a09a420641078bee041a2dbcd731b0e13522dac43100fd161666682211995008e0118021139514ce05680af14e1144605a80b714e1006e00b801b139513e65828b2905e513465088a3c896b) (q (ReplayFast.packedGroup 6 0x14dc2c682a704fe104465b8cbf00ee12c431082351386394c712867f0f1215fc2ec84990fda24bc3c88a130ade379c1108db707b60b8c6708a1c85c735cc71a8a0708820fa42f642218afe28d43c481cd11ea0b8c43b84490d2228cc110895885c71e443c082b700f906de51b8ce1147608f41128a131bce28d42bf87890fda07a46e38ca317960eac655851b018614dc2c682a704fe104465b8cbf00ee12c43108db507b623d429a82351c6a394c7128a1d036e35cc43b82478f861f941f48440847b28dc0f4823d19462f2c1d58cab0a36030c29b858d054e09fc2088cb7197e089403b84b10c4235a46b887c311ae28d44e18e53005a19fc3c4857f0fda284c51e81cd1b8e08d471a84110bb21264123892f0f2215ba123ca3d0a7238946f38abf169633841f48a1d088214742f285bc847b328c5e583ab1956146c06185370b1a0a9c13f8411196e32fc1128077096218846b48d710f86235c0f482351ca628d451d8db50fca28dc71285351b8e1e242bf87ed047a284c6f3423d9c6a11041f485ec844b07a40168225047a28da112c225146d08f651e81cd0bb20dfc24d839f0e96284c1ef4225844a08f42768a35147623d43b58445135a19b418f842b050508f651b8a13044a379c67081b783d2371c5e58a3b0a6a36d451a8235138638d428d8ca301860eac29b82a71956163413f8cb7197e10447298e25138a18841ed823d0882390c722897b0fde1f4c51a867f0f1214242f684c3036d08f66518bcb075632ac65b8cbf082227146338c550bf628ec2028db5146a270c28d80c30a6e16345038d73063e1bb43bf873d05821e2428489091589089651b81e9044a28ec5098532844b08945098a36844b14d451a81e9046a08943368bcb0a36328c06183ab0a6e32ac2c689c3196e10447298e251bce14cc6da8dc71796146c06183ab0a6e0a9c13f8d690eee0f6c71a8cab197e28d451b8ce1138a0bcc2208e431c8a25ec3c485ed02fd08d61dc8a3c844b07a411a8a3519462f2c1d58cab005a394c0f4851b018614dc2c68d69054e09fc3bb8a3318ce31542fd8535044a284c51b4235947614cc5098a36844b14e46518de70a6636d41ed8ce11b8e18f471a8cb7197e38944c182f31ae2110429d8e431c8a36ec200897b0bca1b2c376851c83fb319c1e98a3480ef2f2c03b41e9942228da0decbcb0f7d050628b8246805b00b451b4129950605f204bc565056900b60168097128628d415f8afc812f025c4a182be812f2cd451a867f012e28d44cb8b22812f28d44e48545005a24745298141012e269c3db82c10379025e2a281291426250c04b85331b69025e6338bcb18aa17ec0168a351392284c4a1854519460eac655851b018614dc2c68d7d0f8a35a44f3891d14a6379c72982a704fe11bc29a83db19c2025a0dec9090cf223e45bd41298afe04a20a0ca350f1104a651a8789146a27243bc838c812f328c6558cb7197e10446be89c5061e08946dd86430a7501de5ef87eb05f100b651a867f0a8a250c51e8317005a01a41cb847f086628d44e3841d0c9228043e9871f08560b8c1f98393079e09bc0a0898d0dee1162016c317128628f40e6839708fe151451a802d08d6280c3e983ed00ee28cc3b5809709da0c7c0de8ac8812f250c51e847f0a8a284c0168e251bce371c5e5827d1b6a28d403b8a330ace314c1cb81cd08d6280c2568b85138e33846b48e350a6a146c65180c3075614dc1538cab0b1a09fc23783db0c7a194465b8cbf0822319c2fd85eb096216e43998289144a19643e98a35061e1bb46dd8dcb10ca38a43cd8e39074a391c2328e43050e2c4c277852480ef250c51e847f0a8a284c01687d3146a0e5c0e6846b14060fb42568471065a0cac24a8b8508ea09f414b89c702b204f43b78921139a2c4c03b844d04de01bc2278319012e1a0c570804b02aa07d40fe8241025207a411e899501261504539404b847604f414b84ad039a11fc0b885530ada012c1bd845f046a291a18bc9430a8a0c5c03482bf086728d42b0871f08550c5e59a89430a8a284c5e58e53141a33846f38a3507e235f465183ab1956146c06185370b1a32dc65f8411138a2c6c153827f08de14b46e38a35141e271c29a8c67062e17ec62a85090f12196c1c38909086626cc36884d2871b28d42848387121219e426482b7071914ce51e8b030642126c14c822c89a723e426443179c4a18f43288d7d1ad235c46c382bf1c6a104465b8ca3061e0c5c29d84d31b7a14cc3bf85c28bb7151c06e45af84da36d21e9ca3318a6159c1e945778aee16ba2dbc5b71b7516be1f485db14d6153447785ae8aef25cc2ed8a6b075e23bc42e88ff0aed15062a08ae50df905a610d816889df35f4277867114e117e647a84ed135a1fbc39682dd104205f2046c21d0119151651a8a370cfe151451b8b35146e284c51d849b0bf228f41908b03053208b22a2c57f0f12244451a86450a8917e65088a368bdb15fc3c4855b0bde17b2187cd7d1ad235c46c38411196e328c2db830f0e621bb22f1c411196e328c5e58a1d0d01170e37684ee8b6b03942d94579946a1a6a26fc451082908ce5098a3d147609b4119836306420a6404484de86470a5c119408994760c8c04445698c1e10d21d5c51b118500be72188b1075600ba209ce530825152617984408a471ee44a344d39c4a) (ReplayFast.packedGroup 6 0x146c06185370b1a028c13f8ce1082232dc65f89c50c4238d42bf833d036a3894344810504ba1bb46b987c311ae05ec4fb808d040a36d40a28246812724245018463093e04ac48388bd0aca157c135842b08be06bc58782b480cf2f2c1398cab197e27146b98a3d095e15fc3f5874f0efa1e242bb8c6900ce024a0a4c26b050d04162b28a3d08fe093c21880bd02c606dc2df88db010b15cc16d8a450109036e00382550012036a013ca3304760cf421680890236009c0a440db946e036c2b18909118e17cc3c2857f147a12bc5068a0f020a179c51e847f049e11b42aa892f140606bc4e087d306d210d45754105865e139206dca3d146e28cc2578a3d020a036a0a4c16b030d046e2168a3b011209b45614105812a155206dca3d1482036c19682c511b2053434a40db95a2036c044400984aa28f40e68255057e002204ac14f05cd002612a8a3d095e025412a8a3d08fe1154004892f08560be42354009946e02541538255023624243e98a3d030a0cbc18583e9064236d40038a0f0afe1fac5098de70a6a371c2088bcb0a36328c06188e3196e19d44e08e351c4a028c1178b7513f6394c0828255147a0614196847f000e025408d8a37054e0cbc1178a0308d60e7c3fe88d916ea394c48487d306160fa41908db50656284c6f385351b8e10445e5851b1946030c4718cb71c6a38940518af318a609cc655858d197e09fc2b6800916ce35a43bb83db08820bcc67089c480130dec1178a0300c6092c0a389090fa60c2c4e082c102fa043445a800512be15942e9817b07ee055c106821f0d562104026821900120dfc1578197122e0d4c0dd8618820b2f7c02c8cab0b1a09fc5068105016e05242fa85f304ae1ec4391895d09e61b640d5863b104a23742a3855f0bc21b520a4cbcb17be01646558cbf0ed621ac0c48c6909da0b8c6b482f0820b0a9c11789fb12121f4c18583e908aa15fc6e386750ed6270471a82c102fa23e445a810517961fac5ef8059195632fc6da8a0f12120a9c2bf8a131bce14d44b781490f6217e44358d6918d21ddc17183db09621522082c23312ba2bb4082820503850be62af812a85e312c4192423382ce124c13d422f835e067a0c2c255147a28dc5078909012a0a9c22a87d3138211fc236890b17021d0c40c812b035e156c3cb817d056e0414506897502ae25bc48487b111aa097c21a412f935a0a0a08dc0951115036e50980da821f243c1bf80fa81b728f423f824f073a058c0348a010fa6270451e824f1216036c26d40959796146c65180c304aa28f451b823311c628ec0978e5306420d8c02f80891b6e11fc05184af1426283c506835d07021ed448585331bce1d0c14c880b1b8e2f7c670810f012a08bc2528d6916e200bc13f877718a6046c1ed8d710f8606140494233947a12bc51d812f147a0c841b180890cea1dac4e0847f04661ed448581c7004a060414c845713362c5c3fb88ca81b725842d281af121e0dfc2498b5d0e2e036c27a4257895225dc12b42e397962f7c0de8708830b104465b8ca317962f7c12e848115fe0612153c57f0ed60bfa148c26907322e220c2cca30bca1354011851103090a1e20083ca84af25c42544255942228da11ec2f1075d022651d826d011108be51e832108fe26b433a87dd16be11c20f8c57f03e108862f8887c83e31e142ac41ad895a0e5c238413b827a06b409d418596f21bb208dcca318a6046c0c241ed8f621f9a0dbc28d14822d020d8cb8100f9061620889c482d31b8c03e4163947a03240658a9515a1050615782908277100c0b44007800e2cd451b40a381860a9a04acbf717ea145c306856881130d8c044404b8ab60eb2003c1b7000e012c1ea40939c6a38942de83ef088219440d8406783e21352025ca11146d001e3ed8235000d00661bc8352800f28d451b87890afe06dc3ed8a3d072e19fc23f804b0ed62ce4138859d140628ec1978a370afe28d43c4876b16722dfc1fc841d005a0a3c1cb847f13861d7c4cb898913262834507879700fa0b043d78a09065a24042e3819d16ae1534224842707fa128424488cb04de226c3498715027608bc17e8495115a058c1e7809306de100c03380950cb606ac00c82570bba2924051800704aa0852025ca35036e1f6c51989c3146e15fc33f804b03c607b2025c7db147a06dc1cb8a33124209ac51a802d051e270c19e8c550a7228dc33f847f039a0fd42388475065a273420b8a131326379c0a08a3d092a28dc02581550bad050671a8e250fb606dc6e38a3b0a6a36d45e5851b1946030c1d5853719c212940c28cab196e32fc20889c50c420f6c31e8651146a319c5ef85e31ae6281c3998289144a196451b87890afe1fb41fa8a03147a0e5c0e68b8502b219fc50480710d9612ac0a08503044235a20f6c13d0f1228f423f889f119607341fa81f9150a07b20a0ce351c4a147411e8e351c4a2f2c28e85e51b76372c4328e291c721e6c1d28e4708ca3914143897d12f60504292423d8bca390c29842258afa2b220f4c37511ea12120dbc1b7146d06c671a8dd5068214d439f81b0836f06dc0f4802d044a15fc51a8783147a0c84509823d16962afa11eca3513861e0c33f8a3d08fe073411a890b087508960f481b7147608d40348432836f28dc0f48a3d039a06dc6e38225146a08f42be8ca317960eac655851b0186))) (q (ReplayFast.packedGroup 6 0x17cc2c283e9037a28ec2a18a0f051a154433f87890a120f1450686c906ea036a0decc69037a0e2c4e282f30e660a2420a832504b201e4194825f144908265198c55036a082215dca370c3615fc50882a7057e17a471a80b5144a0fa41d241a5996e069212fc2bf1c69084e51b857f147615443b489f304be1a1437888e70c4e1e7415d8155039a081410a82130aca04aa12fca3b146e150c0b38924823328dc51d85430ed228d433f864f0de20adc51a87890cfe270c4d98233023104fe51d89f3066e1ee44c386d70622142c16040e1870e28dc2bf825f027e28dc51d80e110ea21bc257876913b21e7400589090b922d4c2b5836d14a9038651b8b35146e15fc09f825f138228dc51d8a110ed203845798a3301ca0f4c3e989090616270400585d5174a21043eb884287a71e743788ba5057e03d2070ca3b146e1da42a889c10fa604fc07081cd146e28ec50889371702125c0cf8271125e06ba072ca3714760a9a070c0d701ba0db452a829b108a03840728188821f043c26d430194822bd212fc387146a097c3e98a3884bf28ec51b87f707a5055e51282351c6904fe4e08a37142215fc1e88157065e04fc5a682bf01e9055e51b8a3b0afe27041e88a1104be15fc1c3854312121da42a889c10fa60f6c1e8842b142221bc15b89d90c3612bc3ce800b108217a40ab8819039a24da12fc13f169a0c0407a413f8afe0f443b48a3b0aa227043e9890907b6150c50784930c361bc43ce825f141a002c42085e910ae04fc42c8662810f10ac3e989c10ed224940b389d90f3a0734102808687a319e457040878aa21da44f9862707a2021c38c43db81ae210407085b487b328ec4f985c08127024c07a42b19386247415841b18cd61b2454081b081d316fc2e58b9b01d10f56484837087a719e411840df81be1e2c2d34327921e0d1a16dc67909250b1e3e983ed09250ac6529894f0955053e1448dcb04f2219432a8aa3082502362fd8d690a360d741e084a513ce1dcc3bb8cb7071606941638799064e053c046402988fa0f3c01482b117220b6a1e7cb930cca277a1e5c1af01f50f164e187d3092627ac1ee89b88773110c51a4327926a0c9a1d7c4931751012e2f7804a83f724d40fd43799c6a0de2181c53506050b0e51d82c30582162a1d6c7990e660a2419e8a2510ca13446e58325140a096400d80790a1e0ca21d2c4d108250d966be85b6867b389419e4143828629ea19ec48709a20c9412c807906520cf41b28e350f0d0bae2e782ea844f13dc565822685d7173417543a39386142449284c687431b341724369839a0c8449c8a96863328cc4d3866d12b50bfe3ba82fe811b281418c808d06d10e666f383d915450c9e19384f90632194432a832504b201e41948a25051202345028b2903f5010e22f822b00850e2e02c838a872728cc395862b02f908be1a3822e8633371c18c438d851a181c5a5836d06b10da6328865506d10dee58283798caa1ccc1b4c32505120964512832900f10d866e5840d0512289426f832504b201e44b6832886bf004400a8a9e85670034159435d8a360d841d541758b42249c0ba433d9c9a1462194ce4b0a310c9e6b987c2864b394c1e2431f96560fba18cc63907dd0c5e595863c861f2cac32143038c72190a178ca6f0a5d0b9e20d87cc85c7106c6de4233885608ca0fac36b0651052e0a581f485b7297451e4287942228da0d6c1ad1479095e4fe8b7484ab19fc51b4251942228da04dc0210135093613f846e848f0dfc55f409382a6024a11dc6a1074108be51d89f30da504a60948a3a843f22ec47f88ef15f5037e06f8326812b290404a8a1107fd08663dc86d6842323d4128420f813a0874108820e829f053c1044019851a0d7c00c420d85e613346b441f7924a07da0fac9330b01070e14c8b70837728cc3ba81ba80b301641d541bb8cee23aa0d5ca111479065e3208a0112d6270448e87a6830f2f2c5ef87eb090106166348a350fd60b8a0b5ca330c4a0c0a0b1ca3d13fa247c4f1887107c1053e011851116f1052651d855111ea1da406e82c10ad612a40d489ef10aa1f2c3dd84350cd6219c25940db94760ebc06d41458f5e059a09dc9c90fa6294c31f892f049a13c2082c9090615036e335857a81270e8c5cc408d95c61032013ca3b1182009a042c96b14e9019e48286e0804f1534260400983ea15d2003c255147a07346518bcb001231541398cab0a36030c29b80db0b1a028c13f800704aa28f45198a3719c2104465b8cbf138a188415f8e350afe0cf421681b51c4a12bc5098a0d141e379c6e38909004e0c84197832d15e62a0451d8db502d62f7c12e81810a6a0f6c34486ed1ae61f0c503809307ea394c0338441028a143a013c00704aa036c15f8a3d001212bc3e989091b8e28dc5098de7141e28346518bcb18aa09cc655851b018614dc2c680a304fe28cc6708411196e32fc4e28621138238d42bf833d085a06d409e847f1c4a06b4236890b1702394c24a81af004e14d4095855b011a05ac0828565147a10c405e8163036e16fc042410597be09743768d730f86235c033814502320fa426c8441079616bc27c408d84aa28f40048a33027a10b400380db057e28dc257847f1216202c0a4846d092a009c095855b0aca14d43a18155027606b472987d31212371c5098de719462f2c62a82731956) (q (ReplayFast.packedGroup 6 0x91a054c09f051a28dc51a867f138600041908769141e24e42bf87890c9e073459a8a0d0c2a243c5a5826d08fa0da42168b81126e242c1e387cb01e220640b0870512de07b204fca3700f600040548b03013e0a6408d87d3146a000451b807b01522c0c14d8af114fe19fc190891d13a22a5c5c0893b112102a659a8a36813f28d453f8a3700f600041908b030532027c28388b3121e136c064822c813f2c0c5788299053629fc3e989c306422a5c23e822d17020fb448580c9035e0adc087407b8afe0f42000c0011149017600980c91435000651b8b3501c201ec1bf8a370002161c0c0828d14761da402e836d068e295407980ef065e0cac16281090cce027c0548af3029a03d4519820b09c20a9450181890bde01f44c3839081531da42c3809f0d0e28d44e18b9b0d7a05545a88215140603a43cb807d15ae1d3430f405d8b0e0a342a887690a2615ac06e89ef146617242df85cb062a28340548af300ba2e041ce826904ed02a62e585bf0b8a17245078687146a0af447e89c305ca12a407487cb10ea094a04fc4dd05c101ee00080b9146e28ec00084e301c201ec1b6828d015621d41ac890f0b0e1a1c21680a880f701ec51d809f1c4a2f2c28d811d19c228dc00084e31ad20d245ef87eb00b20f0425287770b0e060450885350aa236d46f387690a26037435a8a3318aa0fa40da825d02a20bcc07e8651039a379c08b8dc7092e0de203dca3b015621d451b8001141e161c5088a3500f6270c28a81cd0f9628342fa85f3126e10d440c892f04e102ae00080b9146e28ec00084e301c202c41b680ab0b0e1a1c0c0828d085a2a041ac890f015102e65198454816302ac04f8e251796146c08e8ce1146e28ec00084e31ad20d245ef87eb00b20f0425287770b0e1a1c0c080e10a72284429a85511b6a379c289888d1466315405c81b504ba054417980fd0ca202c451d856b0bea15444f787690d6a03745078789039a28340d880db0d92050a058cc69023224d4502887905120cf44328dc71b9502ae51b8a3b0002283c2c386870106026451a807b1386145428180b7016202d435e865b141a17d42f9807d13f62534524815b11b9027e51b8a3b0002138c2c3868701c20a340dd842d013e21d458080ab06da0d6448780a8813f00040dd842d147627cc51b84e30b0e1a1c0c080e1051a218403d8a81013e0db41ac890f015102ae51d89f3146e283c2c385510ed215ac44680dd0d6a0f6425480cf0d1a075c50681b90f6102a6041809913821f4c24984fa813f28dc5078587147615442b5888d0916033c45f81d7141a1ec203dc5870d0e28d44e187890a062e6c2554001946e15fc51b8001032202ac070828d14762844257807b10ea09d41ce847f08e101ee51b80e101560004257876900f6027c519861b051a28ec2a880a906560e7406c8a5513ca139c31840a9946e038405580010ed21bc43ce8a3b03220dfc146856d068e15ac2e4409f83220dfc5088a411436032457a407b946e000451a86f10ed21a143274001946e2cd4000405d80ba092c1bf828d086229042b68165068e027c083856a800328dc2bf80e101560524000807b146a06dc5198a3714760a343e882b706fe1da405488c110ee0c2c22483fd068e177c3a68a0301de0c5435540a9946e28ec07080ab029200046e38ce1080a35a403d8c69146a06dc519867518a602a415b8769027e03941194157843228ea072ce25147614d46da8bcb0a3604741a4835d078212943bb84a30bf628dc5088de7167a0544179873305120a8407283e9082a0c9412c807902ae0ca209fca33125627cc34f89a70c5e148a03dc07b0e0e28dc33f87690c9d01ee51d82b7029204fc03d81bd118202ac070837f051a06920dec1bd0e0e28dc33f87690c9d06f607080ab000206dc51b8a3b14220a342a88769041206f415f80f50e0628cc395867f147616542398469009205f421789a11356052c31f877b125106f651b87690cfe193a0dbc431036d052651d8a370461047665b841107d501ee51d8149027e0adc0de82130e0e28ec46080e1051a02ac000892b06fe154420487150ada09bc08e8b7d00f5084e0de8a3b02920adc3838a370cfe270c10487890fee14242618ba8841328ec45e83d6837b28dc33f87690c9d069651d892b00020adc2a884090e2a15b4137811d16fa01ea0a4ca37147608c209fca3b056e0384055837f051a154451b8149147627cc15b8861015603841468551146e04fc0d287b90dae11e44608a5515e60c620d2ca3b13e60adc4308a1113b2059c0c5852706020c6209fca37027d05260e3822f0d0504fe51d8a35063a0adc33f891d0aa21da4507857f0f1208c4506813f0f72035c36b83a1057902ae51b8b350155046665b82088157046410981bd1212371c7128de71b6a28ec29a8ce11796146c5ef87eb00b20f042528773146e283c30d857f0ed21bc40558a0d029235a43bb85430b3231a40d282f301fa19443ce800b01c214e465b8a110e660a2419e88651b96281449a82bb041106f66e38ce11796146c5ef87eb00b20f042528773146e28ec2a18ac91ad21ddc1098e250232038465b85351b6a379c2518651146e28ec2a18ac91ad2059c15b8e25085615fc3f58bdf051a284429a85511b6a33846f38769179627042498233131a2a3c137842f0fce29442f885ef0bea) (ReplayFast.packedGroup 6 0x247419083891382280c5308969035e12a401489a7146e1dac2bf8a8f053609b402f85ac80bb284451b4029800228dc00387c5146e00a45088a3c805300a4519805d1482016424d8a37039a0c845088b3515a1017602e8029146628dc02c8a11166a070c0448af480bb000451b800702c635a400084111796146c65180c311c632dc62a82730dfe2cc40c384b10f4a28cc51b857f0fd62f7c051827f0eee379c02c800708a20c845088b350b460e246e38a030a6a338450e893505ce0c0c399802f10ca372c1718aaf0a121e24158405980b200040038a370f89016602c8a13146d01660008007147601640b18a3680b328dc59a8001010e01646b48a3700ee0dfc1468a3b039a001c48e89c10fa6017451986750ed6269c19d8833057e2a640318a03103225a449e8941127e1c9423d82c10612153443a859080c700040038a33134e1dac33a828d0052092c48e8063028e0c141df82af076e0b3c169804906ea0984222862511b901760148a4100ba2bd203bca3b0a6a35f43e9809113820004014824b039a36d451d8007123a1e6403b8a051b2a008c00d845f056a159404e89cb028e290c40c8823022101de6da8bcb0002146c65180c311c6023417980a30c3a1ddc4f38a3b0f320c0c6f3800708a221e46e3828900ed02460008411196e328c04889c1000207340148007123a2f2c139835d18a631546348a41163a024c6298153092e0252049caf515e6062c5c082c681231bfc67089c4805f379c1448279005d023667084a480b3021c51b8d69166a36d451d85351796146c0008ca30186238c051861d082232dc3f58bdf00b21bfc59887771b8e128c0468de7000e11445778091121227042bf8001000e328c0c281870a120cfc3c485ed18aa157c3f6833b03ee209c3228ab7016e26f2048c4b105e61ccc6708289143a07ec03bcdcb04f201da046cb351b6a28ec29a8dc7141a2bbc5e5851b0002328c06188e3014618742088cb70fd62f7c02c86ff16621ddc2518de7000e114404689090fa62704507857f0002001c48e850916460cfc3c4886b042e21042af84930c8a1e9c35d89fb02be1c72046c18509620bcc399828904f200bc4328dcb03f6338450e4087942228da014c001000e247451a802d138628dc33f8a1314222cd451e81cd0052168c1c0857f048e021c55f40298002001c51b8a35138600a45448807101219fc48e8a3b012628dc0008007005228d450889c3151220244018807147602343f987f50121024e519816b0ed611142654091946a270c2bf8789017a06242228adc811b28d40008007123a15fc3c485b10fda2adc15f8b8c805328dc0148a11147900a651b8a13000207340148a35146e19fc4e1802d000e24741908a11166a168c2bf824707021854043ca03121e253c3c4804b078d00a60008007146e00a40b18a3a805336d451d800108222f2c28d8ca30186238c65b83ab0dfe2cc4051827f1ad21ddc51a8a370cfe00b429c8007123a114429a8029146607f429f8a110962379c59a87a5041a0c3c15f8e351b8e1ccc14482a10caa0c9412c807906520e64502893519c2287203bc865005f0a04192825900f20ca455182bf1c6900a651b8a13146e2cd46f38a3b0a6a00046da84111796146c65180c311c632dc1d586ff1662028c13f8d690eee28d451b867f005a14e4003891d08a2284415f8e351b8e128c67089c5041a1ccc14482a10caa0c9412c807906520e645028935143a1f4c03b8001146a28dc33f89c3005a001c48e80bd0a12175c33c864f02aa00a4095881901da24ec46e4029885a073449b8305041e220c19683b70436050446c4025815a2d92000c001142628da000ca370002284451e4001914a28dc59a809f00020c841b18a370ed200a412386150afe243c507826d08fa009451b89c115de00041b18321010e1764497847d146e15fc3b48091011a00bc4cd4091800200a41b1832104da1854146898105bd0096519831b0bb20e5407a8835004a2d9c27486cf0bd20ccc19c87cb119a06a40488331102e203c47d89f4804b000451b8a3306361764497867504da0d8c190870d0c2a0a343b489c114660b7c34982d3009200942178261045a266c3118966811b1da41088112810f284451b405f86c609b447885d8805f2024403888d13f216aa014c09f00020c8451b89c10fa600a4581829b05322bc45088093045a20fc0648ac080531f4c4e0809f00020c841b18ce11bce28dc48480a518d209440178a3704a227040008363123a2694043805f013e28dc4e0800106c624744d28087142200a202fca330cea0cec14d89b50bb20ecc5c9402f9c4a00bc218842d04da24241c387d313820d8c2ec839501ea0d5441f88b3060e216c3fb83cf05522942017c5d91466314c49783950cea04bc07a883f1166261c0178909116628cc1c3857f13821da45d282ff0c36246408085e9009202a2017cdb700be00bc04640a9824e1a4a046cd7d17962f7c3f58a37011a168c71a402984da10b421885d900520e5407a8354810f24241c3857f0fa627043b485510a860f6c04340a5870e1da433f864f15622c8a04fca37166a000451a809f1606091c14d8b22813f027c51a8a33146e19fc4e1800106421da403d857f0f12193c0e680a516fe089c30a8b4b02fa11f41b48b8112161c1c078409f946e000404f80a9166a)))) (q (q (ReplayFast.packedGroup 6 0xd34507895702aa1a0c0c08173173a15340488a3302de05c4162839700b21fa201bc03d00f600dc0008a4110a6021201bc05d0016001c4928a3714661dac33a89a70092002c003807b00ba28dc01e8057000228cc33a891d1382269c54c87d3065a0cac1978297006e02d4094825707360ab42b683268123002c003876b09c2283422985b2810b12e416240498d3e0df439240378496002c0e6800700020124346817d006e206443083a90f51012600581cd000e1a340be8adb009101860058007156e224c0be84d710b2234201eca371422002c003891d00ba000414b8a370fa601840e6803d138224243e9800b000e247402e8a3700020a9c03d832f04ae0ab201eca3311ca108c0b7807b06560cb41cb8257150204f43b78b89048217fc01e857104d605542b2819513ed01ee000807188fe06b2030c9090afe002c0038a0100d2088410081f10a0a1a3c0428103105a2ada02eca37142228ec19087c90001015e0008a1316dd009600081c70b120c8a005c00b0afe28da005ca3700160b5c51e400b8016015c51d80250145015e02b8a11057d015e07a8025138201745a6400b8002015c0128b6f00f600940008297064212b41b180610fa6270402e883f0f921bd4005405d932e000202bca13146d002e51b876900161e72024c95f1032251201ac001095a0e9c1d48034804b28dc2bf8a130002266402e854b033a02b4059804908462d6c048828f004a28ec0388a3500ae0e5c04e832f0656273401a8b8903aa04b409a826b058607a40bd409d812200041cb8a1116b611fc23840579476015c55d86fb089101c60008049040e0242012ca1300ba2d6c048800116de2afc025890f169628d4005802480af1da42a584c5147602d405680b30bde015c28a82b6809700042bf8b6f157e243c02540678f12019a02eca370122027402e80011332263c51d8551051e1da40548a35014e0dfc03881c70eb20d1c06f40718122012404e805d00e202a451a80a706fe1da40008999131e28ec2a88b5b051e037406b836d068e295406480cb0656199c2a981550b3602ae0718b2e815302440248207000101c65098a3680bb00044c9804916b6024414783970dba28d451b8a1101520174055832b065a08ec03840ab800211fc0d6405d813a28ec1608001051e2d6c0248091072e02ac19789cd171209bc38a81cd00b902ae0008091146e284423f81ac815300041478b5b013a28ec0248091072e1b7451b8a110ed228d44c78997132615440ee89f3063a0cdc34180a9046a2e32054c68d14760004211828f02fa2adc3e5886105fa206419786af061901c600089c300e2056201ac001051e09d45a089cd0069029e2bf8b96813b28dc0008a1104f901265ad8049013a01240008b5b0122029c5098a36814f2dbc1918abf038e243c5a5804b004a28d40058a36813b02a45198a3700021aa42bf8a35083a029a024c0011332265c4c98989013a00044cc898914661dd404881db04c2099c02487ac813b28ec5198775015628d40438a8b15761ebc51b817d0de202744ec40ab80021aa451b40a9942628da053ca370cd228ec2a887750122193c22486fb016a02b40598a3b00020a3c3c48057065e0e32019c3210065024616b8a3c804b02cc0124063946e06ac0318045146e034451a89c3015619fc04880a906ae0dac146832f064228ec3c4842d0d262a6c17e826f014e28dc2bf40a7816202e4378892d0c36029c3ce82c10e261c442c040b9946e150c51a83ae816328d427e8a770dc9018e51b80d118ce314c4348a351466159c5d1875b05da270c055867f0122048c6b48ce1142628446f38357065e0c845ef8dc7147636d43c482270a86024c583853505820bc42528777094602c403182f30e660a2413c80b914762d6c4cb8a3701a228d451989c30cfe089c3c4809305820bb412b83fd0f5e08c205cc2fb0a1e02e451d8a330fbe247419d89f30816033c2a7815702cd02e67128415064a029403c8329144a0afc71a40b18f121bac3248b870ab902ae0488a3701a202ac19080a3147502ae51b8a111479028e51a86790a862ad2048ca3701460dac0488b5b14221c3451e80c5018e02ac51b809101460dac5ad870d038e031c0628a1101a228d43c48767062a2b42055ca33052623643f44091946e034451a809105362c8a048ca3701a228d45ad85090f12270c33f80a306d629541a88359038e243c04883710fee1fec09386b9093a1a4a054ca13146d02965ad82588147284c51b409f86d601141468a2a812328d43c48578811b389431084a3011900a66da84a504fe11bc25185b90e660a2413c85eb143a02441b28029029d027615b827a812b28d4395817f077208142674093946a1b044744063996e018c4c140919b6a12942dc836506c102363288e2501aa0eb2044ca3309d61b043908a3309d612da043ca350cda270c11340779c4a29c41f4837a80c716846338a351466314c2b38b071315017e6298869146616e458289c50046144428f86fe80af28ec254848900ad017615c807c80af0b040a54037806e015a02cc291000100a62288e248003000429e8a368003016400080290ac6280400381970fa6242402e8a3701ee0c841b188af087a0ce202ec0291115016651d888b005300a45098a36805300a451e8a11146d00a60008007039a016424184af00ba) (q (ReplayFast.packedGroup 6 0x28cc11c81330306070444c828d1645016603f82c50a562a9448780a280af02640418493039a028402c892f08fe05740cf404f801628d44e485050142020c04c804f00ae037424980bf146e163c35e86a7017a196c4a68951008e073450988dd085e1a2c5ad8a330472037c09981ef0b05037e1b5818100fe0b144ed81d881bb013c1648a03095a021202bc00100da0b22027ca37146a028404180990f12013c00084930eda0dac023890917522ad402b82fd0d25013e05e8505146a272433e8789097e02640418909009e1b9c39783ae809f21d40384027804e0cac06e4027804e0c8429e8a36804f037406f834b009e009c06d834b004a28ec5c38a370d62064406380df038e013c20280e10056038a013c0250d62031c00588d9026e11fc22581f9004d038651a80e10c92270c35e88ca81c7236409b847f089607e401340e18f0a28d446f8649138619fc0f185970e6e059c08a84a681ab10a411f81be814b034c11b823f05ed01e632a80d5065201e405240df8696037c195802503a21ac206fc53d146d03763878a3681b70cbc21b40d9921e23841a940a998d228d4015888e80c731a451a802b1946090a005c063001501e60548078800f02a400340d7942228f2038c0a900e10236054808c805302a40144077815201da06ac0a9064900be054802e81a302a411a40cf81521762065c0a904f9032643f8a3c817b284451e40bb815209c205cc0a915a102de05487b4816302a457a40af81520afa04bc0a9126d021605483f480e702a448a4051815207fa021c0a908d500d60548304804f02a42ce400d85d228f2003ca3d095a009c2d4800d010a2eb403189090fa602c405b8007074e123c0fa803508ba0142003ca3d004e02bc04284ad12121f4c05880b7052e001c48e842306d601141668bad0b52018c21086df08ee0d1451d843f008601cc19582c50d6219ec01a86350342068c028845b04b501ce51e846700e6290c1228096816f0ea425c40b188460dac14b8063175a28d44e48509108212ec23f8050815f28f425685a9001a28f4256888b09ca28ec19786df005a123a013ca37142628f41cb8a3d004e0cbc256800d0fa602bc0588909010a018c210829706d611fc20e8257060a02ec45b8739092a22f420c807b147a0b140c08565138228cc2568a37108e157c4e785bb08560a540d182b4804f28f42568026816328f42568a3714761b7c19083a70752284c0fa40af947a12b414b8a37111628ec36f832114260e9c1d48baa804f009c51e4085947a021448480af146626b41908a3b065e27043e98a33095a28dc3f787170cea2054428884f04ae22dc07d88bf071e283c3b14085947a12b4042800d052e0dac1a880c715a102be51e80af146a108c0b789c1047201142568085001a24243e983070a1a16ec247834504e20b140c98694815f28f4058847f015d02c61cb8a3c815f28f4256846b049e24244e38a3d065e125c3f78a030fa6264c1e540ab816602dc2e840a9942228da033c1cb0472073423f8b47006610c454088d900cd0206162808102c9029e6e38535134501860308334814728d43c48370805b003c00882ab1755001e015847f039a0e5c0038239083e00b409e818f16a902760d9895302cd0036036800d002603143a8409198a621a451986ff174631a4334881b072502165098a3680f707245a1405188be08e409c8050806b031c01a406f802e007c010805080db12b40124069883e04f41e6876080cf05943a5826480c301b416a405d86d605943fe803b00d501664e38aac80af0a6c14687aa80972774024c6e90c9900f61da82ca806f104465b8ca3124e030c4718036805700ac005403781d603fa01ac2ab02ee0132019c47f0d45001e0058006805b056403789208057034451b4025928608d451b8a110049009e1cb8270804b002c003891d006e28d451b800b005a001c01e8033004e140405780ad004a28ec10f89c90fa60004015804903220ea40b88439124a283c0aa868312ba166c1dd80aa805728dc01b8a35001600b4003803d0066009c05780ad004a28ec10f89c90fa6000414b857f124a284c5078173006a29540ff8375140620641f683bb0bb6059a013c0251476002c00381cd00020a5c48e8a13171a00d41608027065e0cac1968049169205c4015815504de090438a848d1715009e0128a3b142600d40058007123a2e340e68255124a0dfc00084230fa60a5c2bf8a55069e07fc1318375019603245018743112627a41f6815510e60adc01381711706124c13783bd12260b6416740498002273439a4033946a002c01680251476001c053857f121217b42848789067e1a3441a855f123a19fc5078b8d07460b6c142859f00c100960e680010dbe00941d383a90066029a01ec00b006e001c51a89c90fa600b451b8a33103619a40128a3b007a24745098a0f171a2834024832f0bda0b040058007146a07344e4802d107a27a455b89fb105e20ac26b836f0ffe0432024c37f0ed6000414b800b000e15fc52a834f06ea032c06481d3091e20640ff403d946a28dc334876b1392002c01680070afe24242f68b9f0cf226cc19f8ab701da209c19b8144804b002c00381cd0002009424c86df027624bc1d383a913d200cc033804a806f0a1c02e8a37006e01a4500800b000e247400082970fa627044928a790c8e) (ReplayFast.packedGroup 6 0x143af817c80432dfc35f401f8042009451a89c90fa60144484801d147616a40028a3706ae007c092886f175a0c2c4238a3280430734003401f946a272448487890a1219e40d98b2107a9007651b8051039a284c5ad8321019e025c009839f073a11845d0401b883a221200bc869174605a2008c0650022222a000c00101ae031c0138065152a2d8459a807f003a14aa008c02301ae003c005847f001a28d40088a330cea06740328001015e087403d876b13a601b400b842f00e6026c1c38a0313820be43e98909085606bc4c38130802f002c10e847f000201ec03681cd03c2274c00d823f046e022c1b58a330042007c032872508d214843498017084a0ec40218491092a07ac03a812b023e164a00bcd6900020d0c670800b001a018c47184a50eee087423f807b00da274c0578e35003608fc11b8a351b8e38941b58341033a019403982cb013635f41c3826f04da280c248849513820be43e989e7131a36d418982490216005c6f3865116b601da011c0d7001e002c23f800106d600445198675134e08740e6807b0ed6274c0f0806d07920f0c2fb401d8faa243c39d4011801e1c3c23f80010016022c008401b839a01ba007c065080a003451a80010cc2003c2af870f00ca26b45778b5b02562d7c01a40179b8e02b2008c13d047207943d0400f96b6077c007870f125a04bc0068a35005600045198033016200e40478282801f003451a800f0cc20002007c06515920a2a006c00d146e002c0328543044a003451b867f0de22aea006c0bf0002073423f8753002e0dac00d8065001e004400b800d017e28dc33c89c30cfe175c2848789012602240e682c10fa6242415b83fb013a127c45a830b129a1fdc1018094803728cc11c8a0b027a027c21680450306226414d8b22802f003c0088a3700ca005c20287890a1219e4484828b0139005e51980bf08fe073400081c5002202fc51b87890cfe11fc0e6800f1386019428487ef0cf2005c02188d903022424202809c8023004451b401793662ea4095855b05b900465098011053602fc0008357164500460088a33027a000411c80bf08fe07341b58357002e011421680b300d6060c0188b548023005c5ad8d69017e00041ab8d7d19c2008c0078c670016328c12188e3094a279c1a1877706d6030448487d300ca14d46e38011015e38d46f38e250cfe270c1a88b03008e36d425186510f1226cc185809300ed005e05f800106ae0fc2008c67f001e02fc4e1806500021f14509836b018207340088a0f0fa6242400b8b350676283402a8353008e1e242eb80bd0a1203e434e823d0141005e05f80110046003c2288b5b00020dac060800b1466011411c80e718aa21a403285351b8e35a41ab8d7d19c2319c651824311c612944f383430eee07346f383511606011c6da84a308fe006c5828733005e029c502879901462e8c1858384802302fc000835705362c8a007c0bf08fe28dc0118001017e00ac3a98b5b039a284c00e809906d6003c17d828d00e6109400c80c70076016c400819b03320bd41578053168e08dc3f8400f817e284c670802b0046328c0008b5b003a004c01f8c5310d2030c47184a50cc2159c6b48065039a14d46e38de701a238d43a98cb708220f9c6be824d13ce005c0208b5b017e284c3e98001003a0dac0098661138601940078011018e00ec14c8ba101b21a4c02389af0f12142418580ab0969010605c80b7058a36d403d84a3043a117c4e588b1000a2c143998289005e09e40538079140a28943cc8e25138a269c2f6809080330a341b580130132073446c80b9006a0b1424a807b045221ec349801901a603340f3401796b602fc3e9800106d6004c4e180170092031c14c80d9008212f4420850880932d6c05f81cd00ca236405c8035058a064417c8ab4807f00ac0e68239086202c4149842d00ba01b4063816d009a2d1a00ec001017e00ac5ad8067002e00740408033047204f4058865d007e05b40c68048810328cc024c9ad16b602fc03284050cfe1fbc5af812f006a24b4024406787e21fbc5ad80bf00ca101433f8067146604bc58f892d006a0126024855f025501ce1b582fb005611fc3a981cd110a01cc462845f046e08fc4e9807b0136125424887f1014a14a440082690101026e23f81cd0086026c46c83b5114501ce44282fb00e502fe3878a3680470194445401b8046006c5aa40bd946a14243c482bc816700ac0058a3507e102b618b831f0a6a0d6a051ccb711550196032870f146d023e000842f034d018651d808f09060c841b38060801304dc004807a80e70734304404f948212e4162402d895a014415984ad00a20c84241802d00e5009651b86a9039a001a006c04f0fa6156c484800d146e2d6c012406780a200ac03340a1821a032200ac3e50015004e0098015065a07d204cc37701a902261138a34800f001c02840838112002a03fc32b06bd01b603f805080cb0dcc0284059881e002a02bc223001501460368000808f0cbc21b4025839a28d433e87890b1e013c05a89c9004a011c003805110da0f8a028c35707a9011e50980a1010602643b68493004a141451a867d0f120af44e486bd0b1e013c05a819d015a02cc0c080470132020c24980250a0a280c4a6895111ba10bc34580df053a019402880db0209011e02b8059004a011c1b5842f0d16))) (q (ReplayFast.packedGroup 5 0x144009800300ca14d400e8db51b8e001c0548ce100c602cc47184a5049a128c6348a35000a07346518d7d146e284c6f3801100a200243998451005e029c5c280af006a11fc05d8b3714060cb44e5800f138224743e981af12c228146b4803f127a24fc3cc866118a61c5405188c1002d004e7128b85015e00d423f8b370ca238d450189cb001e35a44f38b050e660a24512807912121e34481400999c2001c03180b311c6129465b8c69146a0014208801d1b6a328c6be8003146e01442dc80a3001e27040f981751ad219d419d8bdf13ce0a7c027805e800f000c006400596b601440018a37001e0dac6708d69001a02a41a4806318d2270405981cd082200746da8ca31afa284c6f3801100ca004c003800918a60e5446c839f073a2ae459b80051c6a0a6440081f51b8e222c5ef8909097a036c29a87d3196e238c01b8175160e210418580a309fe0484014808c8013000c51b800f00a2284c009800d146a2ae401f40078006014400686611469001602880c1146e284c009836b11b22ae404c8299007620041a983830456274c1d8803c8007000c0e68006800711fc00a8071064228ec012801f146a28dc0018057000a0b04005839701b628cc151800902f212b41b688ed11e61e2400d8a350f1228cc3b38057001628ec05a8059004227b4486891b06de252c38087ce803701f450189fb13fe010c1b781cf00460af200ac005004a007c51a8a370006015c1cb8071064228ec06d801b0012005456984070585008e17586b2800b009451980030016007c51a800902f226b4041400380e20c8451d80db003e28d400d800902f200142568a3700a2274c042845f0006008c16089c91365009600489cd00e1006e00d82a3039a00b451d84ad072e095c5c2813d146600240bc801f146a28dc3c48b7f010e28ec160879707f620e2011c909093d007e3548a368037284c51b4009872e00240e680068013032c51d8a370d520024005801b00e1002600f8a370546032c51d84ad0d5228d43c4867f138601440e6847f010a01c45c2832d0656002412b86b10fb2246c0448556803f0dac028401b946a28dc00d819105da008c519401b946e150c2028a350f1208c40258503146628d41cb89c3019628ec4e68a370cfe1b14223815500360b441624005800a0734003400588fe007c1cb80690009008e51a8a370f1219fc151805106420cac4e682c514761ac40c087b30a86270428682ef1591006e0ea8a4a800b28cc0158023004a28d40288a370cfe0a8c00d80050f120af45ab872a805701840284023804a28d427e802300a228cc151801b16ae28da011c025146628d451b87890cfe) (q (ReplayFast.packedGroup 2 0x405c400b96b6002c001800f146d002e0018011000a0a3451b8a1300a20dac1a982df00ca001c445800a8023003451a400b88fe2004004c073084a0062003c003146e003c005400580ca222c5ad800300ca14d400e8db51b8e001c0548ce100c602cc47184a5049a128c00281cd1afa28dc5098de70022) (ReplayFast.packedGroup 1 0x51b870f00162d6c0018a37001e001c23f8051018e00141468a370006284c0068a35001228dc0288003018a031c002828d004e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x80008800080800000000000a0000000000000200840200004a0000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x80008800080800000000000a0000000000000200840200004a0000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x80008800080800000000000a0000000000000200840200004a0000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 55, 58, 77, 86, 91, 101, 157, 159, 207, 215, 231, 235, 251] 0x80008800080800000000000a0000000000000200840200004a0000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
