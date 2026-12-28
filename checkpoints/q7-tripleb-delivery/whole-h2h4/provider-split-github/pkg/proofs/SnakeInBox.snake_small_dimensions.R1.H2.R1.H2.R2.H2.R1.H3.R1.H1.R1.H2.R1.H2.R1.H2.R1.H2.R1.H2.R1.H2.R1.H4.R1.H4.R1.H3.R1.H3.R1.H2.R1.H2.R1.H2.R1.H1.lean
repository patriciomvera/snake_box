import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x140e7a284)) (leaf 0x17a2b4558a5)) (.fork (leaf 0xe615429813) (leaf 0x1f23dc738d7))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1e2344678cd)) (.fork (leaf 0x1021e43b875) (leaf 0xdbdb035e)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x152874)) (leaf 0x1fa2f45689d)) (.fork (leaf 0x1ce1bc33863) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1d239c718c7)) (.fork (leaf 0x1722644a889) (leaf 0x10d613266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1596ab292)) (leaf 0x16e2cc53897)) (.fork (leaf 0xba16c2681d) (leaf 0x7f0fc1f03c0700c0))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x19a2b44688b) (leaf 0xf55e3258)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x19e3346584b)) (.fork (leaf 0x1de1bc3582f) (leaf 0x11d80a))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13b846)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x14be9028a)) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0x102159) (leaf 0x1f63cc758bb))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1aa34c4a855)) (.fork (leaf 0x1021fc3b86f) (leaf 0xe6dc6250)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x2bf)) (leaf 0x19a31461845)) (.fork (leaf 0x1d61ac3184b) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1de3b47586b)) (.fork (leaf 0x17a2744a81d) (leaf 0x117e2826c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1656c3298)) (leaf 0x17e2f45d83b)) (.fork (leaf 0xe619431843) (leaf 0xde19c17827))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x16626c49883) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1da3344684d)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xcd593242))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x1f63dc79873)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13f8ce)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 41 3 (by decide))⟩,(up h 86 [85, 82, 94] (by decide))⟩,⟨(up h 41 [42, 57, 9] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(prev h 12 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(inc h 48 3 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 44 4 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨(bitC h 43 0 0 (by decide)),(up h 125 [121, 117, 93] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 15 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(start h 7 (by decide))⟩,(up h 98 [97, 102, 34] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(inc h 51 6 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x145e84506)) (leaf 0x1622b454831)) (.fork (leaf 0x1aa15422815) (leaf 0x2023e47a8d9))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xe0dba372)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x185703604)) (leaf 0x202304588a1)) (.fork (leaf 0x1d21c434865) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0xc611421803) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x17627c4d893) (leaf 0x111e1c436))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x14b866)) (leaf 0x1822e45b839)) (.fork (leaf 0x10aa13) (leaf 0xea1541a815))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1f23646a8c9)) (.fork (leaf 0x11318f) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x19a32c6288d)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x11f88e))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x2023c4778b1)) (.fork (leaf 0x1422744c821) (leaf 0x12f65727a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x14785e)) (leaf 0x16a2cc4a835)) (.fork (leaf 0x1b616c2981b) (leaf 0x20238460881))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x19226444809) (leaf 0xeddd4254)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ce35c63847)) (.fork (leaf 0xfa1b42682d) (leaf 0xb5563234))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1d638c6586b)) (.fork (leaf 0x1be2fc5089f) (leaf 0x11fe38270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x14f86e)) (leaf 0x1f62ec5583b)) (.fork (leaf 0xda19422825) (leaf 0x20230440841))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1be35c6789f)) (.fork (leaf 0x114195) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1de33c6588f)) (.fork (leaf 0x1ea1d432855) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1d22a453889) (leaf 0x13ae6e4da)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(prev h 42 6 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨(up h 42 [34, 10, 106] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(prev h 13 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(prev h 60 7 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 17 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(bitC h 9 1 3 (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x142e7e4fa)) (leaf 0x3b05e0ad1542904602c)) (.fork (leaf 0x1aa15429815) (leaf 0x1fe3dc738b7))) (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1e234466891)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xdedb624c)))) (.fork (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x154878)) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xe21a433865) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x17627c4e89b) (leaf 0x10fe18268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x15d6b3294)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xc217c2d81f) (leaf 0x19222424809))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1c23646b899)) (.fork (leaf 0x13e2444788b) (leaf 0xf95eb25a)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1d636c678cb)) (.fork (leaf 0x108a0f) (leaf 0x11e88c))) (.fork (.fork (leaf 0xa21342580d) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1822844f89d) (leaf 0x13c8c8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c03804006804) (leaf 0x14685c)) (leaf 0x16e2cc51833)) (.fork (leaf 0x1b61ec2e85b) (leaf 0x2023f47a8dd))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1ea3646a855)) (.fork (leaf 0x18622c41803) (leaf 0xe9dcc252)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ce324638c3)) (.fork (leaf 0xda1ac3282d) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x1f63bc758cb)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x11be3026e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x168eca592)) (leaf 0x17e2ec5983b)) (.fork (leaf 0xe61ac31823) (leaf 0x7a0ec1a833))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1aa25449815) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1a233c6588f)) (.fork (leaf 0x1ea1d439865) (leaf 0xd159b244))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1e638c59873)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x13866927e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(prev h 41 7 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 42 [41, 10, 106] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩⟩,⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 13 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(inc h 49 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 6 [8, 2, 14, 22, 38, 70] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 89 [91, 81, 25] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 16 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(prev h 52 6 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x148e8a288)) (leaf 0x10e1b1)) (.fork (leaf 0xc21642a819) (leaf 0x1fa3ec798bb))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1e635c69893)) (.fork (leaf 0x1f61ec2d83b) (leaf 0xe3dc037e)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x18c7112ae)) (leaf 0x1c631c61883)) (.fork (leaf 0x1d61b435863) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1f23a4738a9)) (.fork (leaf 0x17a2744d895) (leaf 0x114e22442))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1626bd296)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xd619c32863) (leaf 0xf616c1d81b))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1f63746d85b)) (.fork (leaf 0x16228448889) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x1da3446688d)) (.fork (leaf 0x1e61cc31833) (leaf 0x120890))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x1f63d4798d3)) (.fork (leaf 0x15629c51883) (leaf 0x13365f4bc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1488e0)) (leaf 0x1ea2e45a835)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x6704e))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1ee3646b897)) (.fork (leaf 0x19623c45883) (leaf 0xf15db256)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1b234464889)) (.fork (leaf 0xe21bc3382f) (leaf 0xb956b236))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x17e27c4b88f) (leaf 0x13a844))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1736df2a0)) (leaf 0x17a2ec5689d)) (.fork (leaf 0xee1bc34867) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1ee1dc39867) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1762b4558a3) (leaf 0x13de74282)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(inc h 43 5 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(prev h 14 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(inc h 62 7 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(inc h 50 7 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(filled h 38 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 18 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(inc h 55 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x141e7c4f6)) (leaf 0x1da2f4588ad)) (.fork (leaf 0x2a4348390560a814c21012) (leaf 0x1ee3cc738d7))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1e2344668c9)) (.fork (leaf 0x1021e43a869) (leaf 0xdcdb2362)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x153876)) (leaf 0x1141bd)) (.fork (leaf 0x1ce19c31827) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x10b13f) (leaf 0x1d239c638a7)) (.fork (leaf 0x1b22e44c889) (leaf 0x10e615266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x15aeae292)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xfa1742a84d) (leaf 0x18620c21803))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x1f23646b8d5)) (.fork (leaf 0x19a2b44e88d) (leaf 0xf75e725a)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1b63346588b)) (.fork (leaf 0x1de1bc2782f) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x12964b276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x14ce9228a)) (leaf 0x1762dc598a3)) (.fork (leaf 0xbe1742d81b) (leaf 0x1f63ac6d87b))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x1021fc2f83f) (leaf 0xe7dc838e)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x10f1c5)) (.fork (leaf 0xe21b435865) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1f63b47586b)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1378be))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x14d86a)) (leaf 0x17a2ec5583b)) (.fork (leaf 0xd619c31823) (leaf 0x7e0ec1782b))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1aa2644a893) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xfa1d439855) (leaf 0xcf597242))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1f63cc69873)) (.fork (leaf 0x10e1a5) (leaf 0x13766727e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(prev h 41 5 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩,⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(pinD h 58 0 (by decide))⟩,(bitC h 29 1 3 (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(inc h 48 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 44 6 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 45 [46, 47, 13] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(prev h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1448d8)) (leaf 0x1622b448831)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0x2023e46c8b9))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1f61ec3985b) (leaf 0xe2dbe37a)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x188f0a2ac)) (leaf 0x1a631461883)) (.fork (leaf 0x1d21a432849) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x113e2043e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1616bb296)) (leaf 0x1722dc4c839)) (.fork (leaf 0x1021842e859) (leaf 0x13a26c0e81b))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x10e1d9)) (.fork (leaf 0x1a224447889) (leaf 0x12f8ae)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1a23346288d)) (.fork (leaf 0x1e61dc39853) (leaf 0xc758730c))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x2023c4748b1)) (.fork (leaf 0x14e29451883) (leaf 0x13165b27a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0880f) (leaf 0x15369f28e)) (leaf 0x1ea2e45a8a5)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x87))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x15623445883) (leaf 0x12b826)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1d232463889)) (.fork (leaf 0x10a16d) (leaf 0x11b806))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1be27c4d88f) (leaf 0x121e3c272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1706d929e)) (leaf 0x1822f45d89d)) (.fork (leaf 0x390360680ca18822024) (leaf 0xde19c27847))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x2023846e8d9)) (.fork (leaf 0x1ae27c4c897) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1de33c6384f)) (.fork (leaf 0xf21dc33837) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1722c454889) (leaf 0x13be704de)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(prev h 14 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(inc h 61 7 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(inc h 50 5 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(bitC h 43 1 0 (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 22 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 71] (by decide)),(inc h 46 5 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(forced h 2 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(pinD h 18 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(bitC h 53 0 4 (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(inc h 54 7 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x144e82502)) (leaf 0x2f0580ad1542904602c)) (.fork (leaf 0xb215422815) (leaf 0x1ee39c5b877))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1ae354698c3)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xdfdb836e)))) (.fork (.fork (.fork (.fork (leaf 0x104121) (leaf 0x15587a)) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x1d21a433865) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ce31c53867)) (.fork (leaf 0x1b62744d893) (leaf 0x110e1a432))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x15e6b5294)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xfe17c2d81f) (leaf 0x7e0bc0f80f))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x1f23646b899)) (.fork (leaf 0x13e23c4580f) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1d636c6588b)) (.fork (leaf 0x1021c436869) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1822844f891) (leaf 0x12d653278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x14f69752c)) (leaf 0x1e62ec59893)) (.fork (leaf 0x1b61ec2f85b) (leaf 0x2023fc60881))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ea35462855)) (.fork (leaf 0x13224444809) (leaf 0x12a824)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ae33c638c3)) (.fork (leaf 0xe21b43282d) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1de3ac6586b)) (.fork (leaf 0x17e2844f897) (leaf 0x11de34270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x14e8ec)) (leaf 0x1762cc5583b)) (.fork (leaf 0xea1b432863) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1aa2d44e895) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1be3446788f)) (.fork (leaf 0xf21d42a835) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x10d1a7) (leaf 0x139e6c280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(prev h 42 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨(up h 42 [44, 34, 10] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 13 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 1 (by decide)),(pinD h 60 0 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(inc h 49 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(prev h 45 4 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 17 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x149e8c288)) (leaf 0x16e2d459893)) (.fork (leaf 0xf21642a819) (leaf 0x1fe3ec798bb))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1b235469895)) (.fork (leaf 0x1021f43685d) (leaf 0x1288a0)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x2b7)) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1d61ec3786b) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0xca13424845) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0x17a2844e895) (leaf 0x1368bc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c05c09006) (leaf 0x1646c1298)) (leaf 0x3703e0600b91682a04c038)) (.fork (leaf 0xe61ac32863) (leaf 0xda19416825))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1f636c6585b)) (.fork (leaf 0x12e25449883) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1ba3346284d)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x1c62cc51883) (leaf 0x1346614c0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1576a7290)) (leaf 0x1ea2d452835)) (.fork (leaf 0xba16c2a84d) (leaf 0x610a212422843084))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x15a2444688b) (leaf 0x12c8a8)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x19e334658c3)) (.fork (leaf 0xfe1bc3584f) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x17e27c4781f) (leaf 0x125643484))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x176ee62a2)) (leaf 0x1822f45689d)) (.fork (leaf 0x1ce1dc34867) (leaf 0xd219c32863))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1e639c718c3)) (.fork (leaf 0x1422644b889) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x2ec3d83c0770e41982b036) (leaf 0x12581a))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1141f5)) (.fork (leaf 0x1d62b45588b) (leaf 0x13f677282)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(inc h 43 7 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(pinD h 15 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(start h 3 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [9, 15, 3, 27, 43, 75] (by decide)),(inc h 51 4 (by decide))⟩,(low h 92 [90, 96, 84, 76, 124, 28] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(inc h 47 6 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 19 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(inc h 56 6 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(low h 59 [60, 57, 51, 43, 27, 123] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(bitC h 57 1 3 (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x14167b4f4)) (leaf 0x17a2c4568a5)) (.fork (leaf 0xe616c29813) (leaf 0x1fe3dc798d7))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1a233c66851)) (.fork (leaf 0x1021e43b859) (leaf 0xdc5b1360)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x17a6ed2a4)) (leaf 0x3783f0600bd1742d05603c)) (.fork (leaf 0xce18c23827) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1722844c889) (leaf 0x10de14266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x159eac556)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xfa1742d81d) (leaf 0x12620c09803))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1c23646b8d5)) (.fork (leaf 0x19a2744888d) (leaf 0x12d82a)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1d6334658c3)) (.fork (leaf 0x1de1bc3382f) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x1da3ac6686d)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x128649276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x14c69128a)) (leaf 0x1e62d4598a3)) (.fork (leaf 0x10c159) (leaf 0x1f63cc6d8bb))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x1021fc3b83f) (leaf 0xe75c738c)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1aa33462845)) (.fork (leaf 0x1d61ac2582b) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1da3ac718ab)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x118e2a26c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x165ec4298)) (leaf 0x1f62f45d8b3)) (.fork (leaf 0xe61ac33863) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1c23746a8cd)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xf21d439835) (leaf 0xce595242))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1f63cc71873)) (.fork (leaf 0x3483905a0ac15029442024) (leaf 0x136e6627e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(prev h 41 4 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩,⟨(up h 41 [45, 57, 9] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(prev h 12 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(inc h 57 6 (by decide))⟩,(low h 94 [93, 96, 90, 86, 126, 30] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(prev h 48 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 44 5 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨(bitC h 43 0 5 (by decide)),(up h 125 [121, 109, 93] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(prev h 15 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(inc h 51 7 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(low h 82 [84, 86, 90, 66, 114, 18] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x146685508)) (leaf 0x1822c456831)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x2023e4748d9))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1e635469893)) (.fork (leaf 0xf61cc3583b) (leaf 0xe25bd24e)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1568fc)) (leaf 0x18e31461883)) (.fork (leaf 0xf21a432829) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x17627c4d88b) (leaf 0x11361f26a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x160eba296)) (leaf 0x1722dc54839)) (.fork (leaf 0x1021842f859) (leaf 0x7a0ec0e81b))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1b23544c859)) (.fork (leaf 0x14224447889) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x19a32c4684d)) (.fork (leaf 0x1e61d439853) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x2023c4768d1)) (.fork (leaf 0x1c22844e891) (leaf 0x13065927a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x15269d28e)) (leaf 0x1ea2f45c8b5)) (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x85))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x11e23445883) (leaf 0xee5d53a8)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1a232463889)) (.fork (leaf 0x10316d) (leaf 0xb6565234))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1f63ac658ab)) (.fork (leaf 0x1be2844f81f) (leaf 0x1398c2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x16f6d729e)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xda19426845))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1be35c4f85f)) (.fork (leaf 0x13e2644b893) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1be33c6384f)) (.fork (leaf 0xf21dc39867) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1722a452889) (leaf 0x13b66f4dc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(prev h 42 7 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 14 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(inc h 50 4 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(inc h 46 3 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(forced h 1 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(bitC h 53 0 1 (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(inc h 54 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x144681286)) (leaf 0x3b0580ad1542904602c)) (.fork (leaf 0xea1742c855) (leaf 0x1ee39c6b8b7))) (.fork (.fork (leaf 0xea0e41a833) (leaf 0x1a233448851)) (.fork (leaf 0xfa1ec3983b) (leaf 0xdf5b736c)))) (.fork (.fork (.fork (.fork (leaf 0x240280300400420780e018) (leaf 0x1816fb2a8)) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xd219c32849) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1de39c63867)) (.fork (leaf 0x13e2744d81b) (leaf 0x110619430))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x15deb4294)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xbe16c2781f) (leaf 0x13a2340e80d))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1f23646b8c9)) (.fork (leaf 0x19e27c4888f) (leaf 0x12e8ac)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1d633c6584b)) (.fork (leaf 0x1021c43786d) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x14227c4e821) (leaf 0x12c651278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x14ee9628c)) (leaf 0x1e62dc59833)) (.fork (leaf 0xf617c2d853) (leaf 0x3fc7d0f61dc3785f07e))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1ea3746a855)) (.fork (leaf 0x18624c41803) (leaf 0xeadce252)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ce33c648c7)) (.fork (leaf 0xda1ac2682d) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x107147) (leaf 0x1f63bc7586b)) (.fork (leaf 0x14227c4d897) (leaf 0x138840))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1696cb594)) (leaf 0x1f62fc5d89b)) (.fork (leaf 0xd219431845) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1aa2744c895) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1a233c6388f)) (.fork (leaf 0xf21d432855) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1ce2dc53827) (leaf 0x140850)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 42 3 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨(up h 42 [44, 46, 58] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 58] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(prev h 13 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 16 [15, 14, 12, 32, 48, 80] (by decide)),(inc h 59 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(inc h 49 5 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(inc h 45 3 (by decide))⟩,(up h 89 [91, 121, 25] (by decide))⟩,⟨(up h 45 [47, 41, 61] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 16 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(prev h 52 7 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x14968b288)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0xf21642a849) (leaf 0x1fa3ec758bb))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1e636c698c3)) (.fork (leaf 0x104a07) (leaf 0xe45c1380)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x2b3)) (leaf 0x1c632c61883)) (.fork (leaf 0x1d61b43582b) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1d239c64869)) (.fork (leaf 0x17a2744d81d) (leaf 0x115623444))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x14c868)) (leaf 0x1f22e45a899)) (.fork (leaf 0xce19431843) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1f636c6985b)) (.fork (leaf 0x1a22c448889) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1a23344684d)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xca58d240))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x1f63d479873)) (.fork (leaf 0x1c629c51883) (leaf 0x133e604be)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1566a5290)) (leaf 0x1ea2d452895)) (.fork (leaf 0xc21742d84d) (leaf 0x79072))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1ae34c63897)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xf25dd256)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1d236464889)) (.fork (leaf 0xde1ac3384f) (leaf 0xba56d236))) (.fork (.fork (leaf 0xb613425843) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x17e27c4b81f) (leaf 0x124e42274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x151872)) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xee1a433847) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1d639c718a3)) (.fork (leaf 0x1ae27c4b817) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xfe1dc33837) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1ea3545a875)) (.fork (leaf 0x1762b45588b) (leaf 0x13e675282)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(inc h 43 6 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 14 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(start h 1 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(inc h 47 4 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(filled h 56 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 18 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x14267d4f8)) (leaf 0x1da2f45682d)) (.fork (leaf 0xb215429815) (leaf 0x1ee3cc6b8b7))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1c234466891)) (.fork (leaf 0x1021e434839) (leaf 0xdd5b3364)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x17def42a6)) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1ce19c23827) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1ce38c638a7)) (.fork (leaf 0x13e2744d893) (leaf 0x134838))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x14a8e4)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x1ba1742a81d) (leaf 0x1322240c809))) (.fork (.fork (leaf 0x10b139) (leaf 0x1b235c6a859)) (.fork (leaf 0x19a2744680d) (leaf 0xf85e925a)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1d63346584b)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0x1e23bc758cf)) (.fork (leaf 0x14227c4e899) (leaf 0x12a64d276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x14d69328a)) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0xf61742d84b) (leaf 0x10ea1b))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1b235462855)) (.fork (leaf 0x12622c41803) (leaf 0x1298a2)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1181c5)) (.fork (leaf 0xfa1b435865) (leaf 0x1f63cc758e3))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1da3ac5586b)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x11ae2e26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1686c9590)) (leaf 0x1f62f45d83b)) (.fork (leaf 0xe619c31823) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ba3546685d)) (.fork (leaf 0x1aa2744a893) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xea1cc32855) (leaf 0x122894))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1e638c698b3)) (.fork (leaf 0x16e2a4538a3) (leaf 0x137e6827e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(prev h 41 6 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩,⟨(up h 42 [41, 44, 10] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 12 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(inc h 58 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(pinD h 49 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(bitC h 27 0 5 (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 44 7 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 45 [46, 37, 61] (by decide)),(conC h 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 16 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(bitC h 33 1 5 (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(prev h 52 5 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x148689288)) (leaf 0x3603c0600b115c2a048030)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1fa3ec798eb))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1b635c69853)) (.fork (leaf 0x1f61ec3585b) (leaf 0xe35bf37c)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1578fe)) (leaf 0x19631c61883)) (.fork (leaf 0xf61bc3686b) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1e23a473869)) (.fork (leaf 0x1b627c4d81b) (leaf 0x114621440))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x161ebc296)) (leaf 0x1822e45a8a9)) (.fork (leaf 0x1021842c821) (leaf 0xbe16c0f81b))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1be3746d85b)) (.fork (leaf 0x16224446889) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1da374688cd)) (.fork (leaf 0x1e61ec39833) (leaf 0xc8589310))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x16629451883) (leaf 0x132e5e27c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1546a128e)) (leaf 0x1ea2e45a895)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x5702e))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1be3646b8d3)) (.fork (leaf 0x13623c45883) (leaf 0xf05d9256)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1b232462889)) (.fork (leaf 0xe21bc3582f) (leaf 0xb8569236))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x17e27c4d81f) (leaf 0x122e3e272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1508f0)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xbe16c2784b))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x2023846c8a1)) (.fork (leaf 0x16e27c4b893) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1de37c6784f)) (.fork (leaf 0xfe1dc39837) (leaf 0x124898))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1d22e454889) (leaf 0x1418d2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(inc h 43 4 (by decide))⟩,(low h 88 [87, 84, 96, 72, 120, 24] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(prev h 14 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(inc h 50 6 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(inc h 46 7 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(filled h 22 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x145683504)) (leaf 0x1822c4568a9)) (.fork (leaf 0xba15422815) (leaf 0x2023e47b8b9))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1ae35469893)) (.fork (leaf 0xfe1ec3585b) (leaf 0xe05b9370)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x184f022aa)) (leaf 0x2023045f8b9)) (.fork (leaf 0xe21a432849) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x9611421803) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1b62744d88b) (leaf 0x11161b434))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x15eeb6294)) (leaf 0x1822e45b8a9)) (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x7a0d40e815))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1b235c4c859)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1a23346588d)) (.fork (leaf 0x1021c436831) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x114a27)) (.fork (leaf 0x1822844e899) (leaf 0x13d84a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x15069928c)) (leaf 0x16a2cc52895)) (.fork (leaf 0xb614c2581b) (leaf 0x2023c470881))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ea3544a855)) (.fork (leaf 0x19224444809) (leaf 0xecdd2254)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ce35c638c3)) (.fork (leaf 0xfa1b43282d) (leaf 0xb4561234))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1be2844f88f) (leaf 0x11ee36270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x16c6d129c)) (leaf 0x1f62ec5983b)) (.fork (leaf 0xca18c22825) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x19e32c6388f)) (.fork (leaf 0xfa1d432835) (leaf 0x123896))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1622a453889) (leaf 0x13a66d4d8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(prev h 42 5 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨(up h 42 [46, 34, 10] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 13 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(inc h 60 6 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(inc h 49 7 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(inc h 45 6 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨(up h 45 [41, 37, 13] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 17 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(inc h 53 6 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1458da)) (leaf 0x1762d4598a3)) (.fork (leaf 0x1b21642a819) (leaf 0x1fe3ec758bb))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1aa34c62855)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xe65c5250)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x2bb)) (leaf 0x1aa324628c3)) (.fork (leaf 0x1d61bc3582b) (leaf 0x1f63ac6d8cb))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1f63bc768eb)) (.fork (leaf 0x1ba2f45089d) (leaf 0x11762726c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x164ec2298)) (leaf 0x17e2f45d8ab)) (.fork (leaf 0xd619431823) (leaf 0xea1941a825))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1a625449883) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0xde0bc15827) (leaf 0x19a3144684d)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x121812))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x1ea3cc59873)) (.fork (leaf 0x15a2a4528a3) (leaf 0x134e624c2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x149862)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xba16c2a81d) (leaf 0x640a813024043084))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x15a2744688b) (leaf 0xf45e1258)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1d633c668cb)) (.fork (leaf 0xde1ac2782f) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x126645274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1776e72a2)) (leaf 0x1fa2f45a89d)) (.fork (leaf 0x1ce1a433847) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1b22644b889) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1a233c668c9)) (.fork (leaf 0x105177) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1d62ec5588b) (leaf 0x142854)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 44 [42, 12, 108] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 15 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(start h 5 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(inc h 51 5 (by decide))⟩,(up h 93 [94, 95, 85] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 55] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(pinD h 48 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(inc h 56 7 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(bitC h 58 0 2 (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x14167b284)) (leaf 0x17a2b45582d)) (.fork (leaf 0xe616c29843) (leaf 0x1fe3dc798e7))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1a233c66891)) (.fork (leaf 0x1021e43b869) (leaf 0xdc5b124a)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1528f4)) (leaf 0x17a2b44e83d)) (.fork (leaf 0xee19c31847) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1d239c718a7)) (.fork (leaf 0x1b22644a889) (leaf 0x10d613424))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x159eac292)) (leaf 0x16e29c4b837)) (.fork (leaf 0x1ba1742d84d) (leaf 0x11620c05803))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x15a2744888d) (leaf 0xf5de4258)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1b6334658c3)) (.fork (leaf 0xde19c2782f) (leaf 0x11d88a))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1da3ac668ad)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13b8c6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x14be9051e)) (leaf 0x1762d459833)) (.fork (leaf 0x108159) (leaf 0x1f63cc7587b))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x1021fc3b85f) (leaf 0xe75c7250)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x63e)) (leaf 0x1aa334648c5)) (.fork (leaf 0x1d61ac3182b) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x103145) (leaf 0x1f63b4758e3)) (.fork (leaf 0x17a2744681d) (leaf 0x11862926c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1656c3584)) (leaf 0x17a2ec598ab)) (.fork (leaf 0xe619431823) (leaf 0xee19c1b827))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1a62cc49883) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xf21d439865) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13666527e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 41 4 (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩,⟨(up h 41 [45, 33, 57] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 12 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(inc h 48 4 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(prev h 44 4 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨(bitC h 43 0 3 (by decide)),(up h 125 [121, 117, 61] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 15 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(finish h)⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(prev h 51 6 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x146685286)) (leaf 0x1822c456891)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0x2023e47a8b9))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1e6354698c3)) (.fork (leaf 0xf61cc3585b) (leaf 0x12781e)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x15687c)) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xf21a432849) (leaf 0x1f63ac5d8ab))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1b627c4d893) (leaf 0x1358ba))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1606b9296)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0x10c15f) (leaf 0x13e25c0f817))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1b235464859)) (.fork (leaf 0x12223c46889) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ba3346584d)) (.fork (leaf 0x1e61ec3a873) (leaf 0xc658523e))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x2023c4768e9)) (.fork (leaf 0x1822844e891) (leaf 0x12fe5827a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1478de)) (leaf 0x17a2e45a895)) (.fork (leaf 0x1b61ec2d84b) (leaf 0x5))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1922a444809) (leaf 0xee5d5254)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x19231c62889)) (.fork (leaf 0x2d83b03e0700da1a82602c) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1d638c5586b)) (.fork (leaf 0x17e2844f81f) (leaf 0x139842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x14f8ee)) (leaf 0x1f62ec4d83b)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xba15426845))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x117195) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x19e32c4784f)) (.fork (leaf 0x1ea1d432835) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1622a452889) (leaf 0x13b66f280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 42 7 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 14 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(pinD h 61 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(inc h 50 3 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(bitC h 46 0 5 (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(forced h 1 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(low h 54 [53, 56, 62, 38, 22, 118] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(bitC h 9 1 5 (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x143856)) (leaf 0x3b05e0b015a2a84602c)) (.fork (leaf 0xba1642a845) (leaf 0x1fe3dc6b8b7))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1e234466851)) (.fork (leaf 0xfa1ec3985b) (leaf 0xdf5b724c)))) (.fork (.fork (.fork (.fork (leaf 0x240280300400420780e010) (leaf 0x1548f8)) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xf21a433865) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1de39c638a7)) (.fork (leaf 0x1b627c4e89b) (leaf 0x110619268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x15d6b3564)) (leaf 0x1822e45b8b5)) (.fork (leaf 0xfe17c2d84f) (leaf 0x7a0b40e80d))) (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x1c23646b859)) (.fork (leaf 0x19e2444788b) (leaf 0x12e82c)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1d633c6588b)) (.fork (leaf 0x10c16f) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1c22844f89d) (leaf 0x12be50278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c03803405004) (leaf 0x1468dc)) (leaf 0x1e62dc59893)) (.fork (leaf 0x1b61742d81b) (leaf 0x3f47d0f41d83705e07c))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1b23544a855)) (.fork (leaf 0x14624c41803) (leaf 0xea5cd252)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ae33c648c7)) (.fork (leaf 0xfa1b43584d) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x104147) (leaf 0x1f63bc758ab)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x11c63126e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1696cb29a)) (leaf 0x17e2ec5583b)) (.fork (leaf 0xda1a432863) (leaf 0xea1cc1a833))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x16a2744c895) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1de344678c7)) (.fork (leaf 0xea1cc2a835) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1e634c59873)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1386694d0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(pinD h 42 0 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨(up h 42 [44, 46, 34] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 13 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 16 [15, 14, 8, 32, 48, 80] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(prev h 49 4 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 13] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 6 [5, 2, 14, 22, 38, 70] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 16 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(inc h 52 7 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x148e8a512)) (leaf 0x1101b1)) (.fork (leaf 0x1b21842c855) (leaf 0x1fa3ec758db))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1e635c69853)) (.fork (leaf 0x102a03) (leaf 0xe45c124e)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x18ff1862e)) (leaf 0x1a632c61883)) (.fork (leaf 0x1d61b43584b) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1f23a473869)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x11562326a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1626bd578)) (leaf 0x1722d454839)) (.fork (leaf 0xe619c32863) (leaf 0x1422741081d))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1f637c6d85b)) (.fork (leaf 0x1a228448889) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1da3446684d)) (.fork (leaf 0x1e61cc29833) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1f63d4798b3)) (.fork (leaf 0x16629c51883) (leaf 0x133e6027c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x155ea4290)) (leaf 0x1ea2f45a835)) (.fork (leaf 0xc21742d855) (leaf 0x6a054))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1be35c698c7)) (.fork (leaf 0x15626c45883) (leaf 0xf1ddc256)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1d234464889)) (.fork (leaf 0xe21bc2782f) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x13e25c4781f) (leaf 0x13a8c4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x173ee02a0)) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x1ce1bc34867) (leaf 0xba16c2a853))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1d639c718c3)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1ee1dc39837) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1d62b4558a3) (leaf 0x13de744e6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(prev h 43 5 (by decide))⟩,(bitC h 23 1 1 (by decide))⟩,⟨(up h 44 [42, 48, 108] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 14 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(prev h 63 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(prev h 50 7 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(inc h 47 3 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(filled h 41 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 18 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(inc h 55 7 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x14267d284)) (leaf 0x17a2b45282d)) (.fork (leaf 0x108153) (leaf 0x1ee3cc738b7))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1a233464851)) (.fork (leaf 0x1021e434859) (leaf 0xdd5b324a)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1538f6)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1ce1dc33847) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1d239c53867)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x10e615428))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x15b6af292)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xba1542681d) (leaf 0x12222408809))) (.fork (.fork (leaf 0x102139) (leaf 0x1b235c6a899)) (.fork (leaf 0x15a2744680d) (leaf 0xf7de825a)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1d63346588b)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1e23bc758e7)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x129e4c276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x14ce92522)) (leaf 0x1762dc59893)) (.fork (leaf 0xf61742d853) (leaf 0x1f63ac5d87b))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1b235462895)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x129822)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1131c5)) (.fork (leaf 0xe21b43584d) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1da3ac6586b)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x11a62d26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1686c929a)) (leaf 0x1f62f45d89b)) (.fork (leaf 0xe619c31843) (leaf 0xde1ac1782b))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1ba3546689d)) (.fork (leaf 0x16a2744a893) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xfa1d439835) (leaf 0x122814))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1f63cc59873)) (.fork (leaf 0x1131a5) (leaf 0x1376674cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 41 6 (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩,⟨(bitC h 40 0 3 (by decide)),(up h 123 [121, 115, 91] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 12 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(inc h 48 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(prev h 44 6 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 45 [46, 41, 61] (by decide)),(up h 125 [117, 93, 61] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 16 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(bitC h 33 1 3 (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(inc h 52 5 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x147e88288)) (leaf 0x1e22c456831)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0x3e47b0f41d03605c078))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1b635c69893)) (.fork (leaf 0xf61ac2d83b) (leaf 0xe35bf24e)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x15787e)) (leaf 0x1c631461883)) (.fork (leaf 0x1d21a432829) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1e23a4738a9)) (.fork (leaf 0x17627c4d81b) (leaf 0x11462126a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1616bb574)) (leaf 0x1f22e45b839)) (.fork (leaf 0x1021842c851) (leaf 0x7e0ec0f81b))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1101d9)) (.fork (leaf 0x14224446889) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1a23346284d)) (.fork (leaf 0x1e61ec39853) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x2023c4688b1)) (.fork (leaf 0x15629451883) (leaf 0x13e84c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x153ea028e)) (leaf 0x1722d452835)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x5602c))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x19623445883) (leaf 0x12b8a6)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1a232462889)) (.fork (leaf 0xe21bc3584f) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1d632c5586b)) (.fork (leaf 0x1be2fc4f89b) (leaf 0x12263d272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x150870)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xba16c2684b))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x2023846c8d1)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x19e31c4784f)) (.fork (leaf 0xfe1dc39867) (leaf 0x124818))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1d22c454889) (leaf 0x141852)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(inc h 43 3 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 14 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(prev h 50 5 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(inc h 46 6 (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(filled h 21 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 79 [77, 95, 111] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108a0f) (leaf 0x145683286)) (leaf 0x3b05e0b015a2a85208c)) (.fork (leaf 0x1aa1642a815) (leaf 0x1ee35c5b877))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xfe1ec3986b) (leaf 0xe05b924c)))) (.fork (.fork (.fork (.fork (leaf 0x10b121) (leaf 0x1558fa)) (leaf 0x118a2f)) (.fork (leaf 0xe21a433849) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1762744d88b) (leaf 0x11161b268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x15e6b5568)) (leaf 0x1722dc5a839)) (.fork (leaf 0xfe17c2781f) (leaf 0xde13c1780f))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1f23646b859)) (.fork (leaf 0x19e27c4780f) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1ba344668cb)) (.fork (leaf 0x1021c436851) (leaf 0xc4581300))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x1de39c6786f)) (.fork (leaf 0x1c22844f891) (leaf 0x12de54278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x14fe9828c)) (leaf 0x17a2d4598a5)) (.fork (leaf 0xf616c2984b) (leaf 0x2023e470881))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1aa3144a855)) (.fork (leaf 0x15224444809) (leaf 0x12a8a4)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ce33c638c3)) (.fork (leaf 0xfa1b43284d) (leaf 0x11a804))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1de3ac5586b)) (.fork (leaf 0x17e2844f88f) (leaf 0x11e635270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x16bed029c)) (leaf 0x1f62ec5989b)) (.fork (leaf 0xda19431845) (leaf 0x1722d41c835))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1be36c6789f)) (.fork (leaf 0x1aa2744a815) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1de3446788f)) (.fork (leaf 0xfa1d432855) (leaf 0x123816))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x15229c52889) (leaf 0x13a66d280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 3 (by decide)),(inc h 42 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨(up h 42 [44, 10, 106] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 13 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 5 (by decide)),(pinD h 60 1 (by decide))⟩,(conC h 11 (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(prev h 49 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 102 [101, 104, 110] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(inc h 45 5 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩,⟨(up h 45 [41, 37, 61] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 17 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(inc h 53 5 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x149e8c516)) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0x1b21e42c855) (leaf 0x1fe3ec758db))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1aa34c62895)) (.fork (leaf 0x1021f43683d) (leaf 0xe5dc4250)))) (.fork (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x2b9)) (leaf 0x19a324628c3)) (.fork (leaf 0x1d61bc3584b) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1101e9)) (.fork (leaf 0x17a2844e88d) (leaf 0x116e2626c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x1646c1580)) (leaf 0x1101b9)) (.fork (leaf 0xd619431843) (leaf 0x15a29416825))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1f636c4d85b)) (.fork (leaf 0x16625449883) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1da3346288d)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1ea3cc69873)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x134e6227c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x157ea8290)) (leaf 0x1ea2d44a835)) (.fork (leaf 0xfa1742d855) (leaf 0x2402803004003004))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x19a2444688b) (leaf 0xf3de0258)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1b633c668cb)) (.fork (leaf 0xfe1bc3582f) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1be27c4781f) (leaf 0x125e44274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x176ee65ca)) (leaf 0x17a2d45689d)) (.fork (leaf 0xd219c23827) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1e639c718a3)) (.fork (leaf 0x1722644b889) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x104177) (leaf 0x12589a))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1d62ec558a3) (leaf 0x13f6774ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(prev h 43 7 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨(up h 44 [42, 60, 108] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(inc h 15 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(start h 4 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(prev h 51 4 (by decide))⟩,(bitC h 27 1 1 (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(inc h 47 7 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(prev h 56 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x141e7c284)) (leaf 0x1da2c4568a5)) (.fork (leaf 0x1a61cc2d853) (leaf 0x1fe3dc798b7))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1c2344668c9)) (.fork (leaf 0x1021e43b839) (leaf 0xdcdb224a)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x17aeee2a4)) (leaf 0x10f1bd)) (.fork (leaf 0x1ce19c31847) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1b22844c889) (leaf 0x10de14426))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x15a6ad292)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0x1ba1742d81d) (leaf 0x14620c11803))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x19a2b44888d) (leaf 0x12d8aa)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1d636c668cb)) (.fork (leaf 0xfe1bc2782f) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1e23b4668ad)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x128e4a276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x14c691520)) (leaf 0x1e62d459893)) (.fork (leaf 0xf617c2e85b) (leaf 0x1f63ac6d8bb))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1ba3646a895)) (.fork (leaf 0x1021fc3783f) (leaf 0xe7dc8250)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3883906a0c818a30842044)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1da3ac7186b)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13783e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x165ec4586)) (leaf 0x17a2ec5983b)) (.fork (leaf 0xd619c31843) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1c23746689d)) (.fork (leaf 0x13a2644a893) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xfa1d439865) (leaf 0xced96242))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x1f63cc698b3)) (.fork (leaf 0x3483905a0a814a28842024) (leaf 0x136e664ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 41 5 (by decide))⟩,(up h 86 [88, 82, 118] (by decide))⟩,⟨(up h 41 [45, 57, 105] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(inc h 57 7 (by decide))⟩,(bitC h 29 1 1 (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(inc h 48 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(prev h 44 5 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 45 [46, 47, 61] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(prev h 51 7 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(low h 82 [81, 84, 90, 66, 114, 18] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x144858)) (leaf 0x1e22c456891)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0x2023e4748b9))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1b635c698c3)) (.fork (leaf 0xf61cc2d83b) (leaf 0xe2dbe24e)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1887092ac)) (leaf 0x19631461883)) (.fork (leaf 0x1d21e434865) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1b627c4d88b) (leaf 0x113e2026a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x160eba572)) (leaf 0x1f22e45b899)) (.fork (leaf 0x1021842f851) (leaf 0xba16c0e81b))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x3b03e0700d91a83204c058)) (.fork (leaf 0x16224447889) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ba344668c5)) (.fork (leaf 0xee1cc31853) (leaf 0xc758723e))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x2023c4748d1)) (.fork (leaf 0x14227448821) (leaf 0x130e5a27a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x152e9e28e)) (leaf 0x17a2e45a835)) (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x7))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x13623445883) (leaf 0xeedd63aa)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1b232463889)) (.fork (leaf 0x10716d) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1f63ac6586b)) (.fork (leaf 0x13e26c4b88f) (leaf 0x12163b272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x16fed829e)) (leaf 0x1822f45d8ad)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xea1942a845))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1fe37c6789f)) (.fork (leaf 0x16e27c4c897) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1de33c6388f)) (.fork (leaf 0xf21dc39837) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1d22a452889) (leaf 0x13be70280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 14 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(inc h 61 6 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(prev h 50 4 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(low h 108 [106, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(inc h 46 4 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩,⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(forced h 2 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 17 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(bitC h 53 0 3 (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(inc h 54 6 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x144e82286)) (leaf 0x3b05e0b015a2a85202c)) (.fork (leaf 0xba1642a815) (leaf 0x1ee39c6b877))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xfa1ec3585b) (leaf 0xdfdb824c)))) (.fork (.fork (.fork (.fork (leaf 0x102121) (leaf 0x181efc2a8)) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xd219c32829) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1de39c53867)) (.fork (leaf 0x1762744d893) (leaf 0x110e1a268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x15deb4566)) (leaf 0x1722dc5a899)) (.fork (leaf 0x1be17c2d84f) (leaf 0xda1341680d))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1b235c64859)) (.fork (leaf 0x19e27c4788b) (leaf 0xfadee25c)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1d636c658c3)) (.fork (leaf 0x1021c437831) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1de3ac6786f)) (.fork (leaf 0x1822844f899) (leaf 0x12ce52278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x14f69728c)) (leaf 0x1e62ec598a3)) (.fork (leaf 0xbe16c2981b) (leaf 0x2023fc70881))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1ea35462895)) (.fork (leaf 0x18628c41803) (leaf 0xeb5cf252)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ce35c648c7)) (.fork (leaf 0xe21b43284d) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1de3ac658ab)) (.fork (leaf 0x14227c4b88f) (leaf 0x1388c0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x14e86c)) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xd219431825) (leaf 0xee1cc1b833))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1aa2d44c895) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1de37c688cf)) (.fork (leaf 0xf21d432835) (leaf 0xd259d338))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x1408d0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 42 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨(up h 42 [44, 46, 10] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 13 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 0 (by decide)),(inc h 59 7 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(prev h 49 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 119 [117, 103, 55] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(inc h 45 4 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 45 [47, 41, 13] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 16 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x14968b514)) (leaf 0x16e2d4598a3)) (.fork (leaf 0x1b21642a849) (leaf 0x1fe3ec798eb))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1e636c69893)) (.fork (leaf 0x1021f43d85d) (leaf 0x128820)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x2b5)) (leaf 0x1c634c61883)) (.fork (leaf 0x1d61bc35863) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1d239c54869)) (.fork (leaf 0x1ba2744d81d) (leaf 0x13683c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x14c8e8)) (leaf 0x1722d44c839)) (.fork (leaf 0xce19431823) (leaf 0x7a0d416825))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1b634c4d85b)) (.fork (leaf 0x340580a012223846010) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1da374668c5)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x1662ac51883) (leaf 0x13466127c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x156ea6290)) (leaf 0x16a2944a835)) (.fork (leaf 0xc21742d81d) (leaf 0x2102202402803004))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x13a2444688b) (leaf 0x12c828)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xde1ac3382f) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x125643274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1518f2)) (leaf 0x1822f45a89d)) (.fork (leaf 0xee1a433827) (leaf 0x20238440861))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1d639c71863)) (.fork (leaf 0x13225c4a889) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xb615429843) (leaf 0x3e83f07c0f51e43905a074)) (.fork (leaf 0x1d62ec568ab) (leaf 0x13ee76282)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(prev h 43 6 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(pinD h 15 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(start h 2 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(inc h 47 5 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(pinD h 56 1 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(low h 122 [121, 124, 126, 114, 90, 58] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x142e7e284)) (leaf 0x3b05e0b015a2904602c)) (.fork (leaf 0x1aa1d42a853) (leaf 0x1fe3dc738d7))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1c234466851)) (.fork (leaf 0x1021e42c839) (leaf 0x12681c)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x17e6f52a6)) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1ce38c53867)) (.fork (leaf 0x13e2744d88b) (leaf 0x1348b8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x15ceb2294)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xc217c2d84f) (leaf 0x15222414809))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1c23646b8c9)) (.fork (leaf 0x19a2b44680d) (leaf 0xf8dea25a)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1d633c658c3)) (.fork (leaf 0x10616f) (leaf 0x11e80c))) (.fork (.fork (leaf 0x10114b) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x14227c4e891) (leaf 0x13c848)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x14d693524)) (leaf 0x1e62dc598a3)) (.fork (leaf 0xba16c2581b) (leaf 0x110a1f))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1ea3646a895)) (.fork (leaf 0x14622c41803) (leaf 0xe95cb252)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ae324638c3)) (.fork (leaf 0xda1ac3284d) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1de3ac7186b)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x11b62f26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x168eca29a)) (leaf 0x1f62fc5d8b3)) (.fork (leaf 0xe61ac31843) (leaf 0x720dc1a833))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1fa3746689d)) (.fork (leaf 0x1aa2d44a893) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xea1cc32835) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1e638c69873)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x137e684ce)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 41 7 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 42 [41, 58, 106] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 13 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(inc h 58 7 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(inc h 49 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(prev h 44 7 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 45 [46, 37, 13] (by decide)),(conC h 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 16 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(inc h 52 6 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x148689510)) (leaf 0x360300588ae1582a048030)) (.fork (leaf 0xc21642a849) (leaf 0x1fa3ec798db))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1e635c698c3)) (.fork (leaf 0x1f61ec3583b) (leaf 0xe3dc024e)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x18bf102ae)) (leaf 0x1a631c61883)) (.fork (leaf 0x1d61bc3686b) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1422744d895) (leaf 0x114e2226a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x103115) (leaf 0x161ebc576)) (leaf 0x1822e45a899)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x13e26c0f81b))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1ba36c6985b)) (.fork (leaf 0x1a224446889) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1ba3446684d)) (.fork (leaf 0x1e61cc31853) (leaf 0x120810))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x1c629451883) (leaf 0x13365f27c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x148860)) (leaf 0x1722d44a835)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x5b036))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1be3646b897)) (.fork (leaf 0x15623c45883) (leaf 0xf0dda256)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1d232462889)) (.fork (leaf 0xe21bc3384f) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1be27c4d81f) (leaf 0x12363f272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x172ede2a0)) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xf61ac2d84b))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1ae27c4b893) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xee1cc33837) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x13d673282)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(prev h 43 4 (by decide))⟩,(low h 88 [87, 86, 84, 96, 72, 24] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 14 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(inc h 62 6 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 1 (by decide)),(prev h 50 6 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(filled h 26 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 18 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(inc h 55 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x145e84286)) (leaf 0x1e22c4568a9)) (.fork (leaf 0x1aa1742a815) (leaf 0x2023e47a8e9))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1ae35469853)) (.fork (leaf 0xfe1ec3583b) (leaf 0xe0dba24c)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1857032aa)) (leaf 0x2023045e8b9)) (.fork (leaf 0xe21a432829) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0xa611421803) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x111e1c268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x15eeb656a)) (leaf 0x1822e45b899)) (.fork (leaf 0x10115f) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1c23646a899)) (.fork (leaf 0x10d18f) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1ba334658c5)) (.fork (leaf 0x1021c428831) (leaf 0x11f80e))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x2023c4778d1)) (.fork (leaf 0x1c22844e899) (leaf 0x13d8ca)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x150e9a28c)) (leaf 0x16a2cc52835)) (.fork (leaf 0x1b61ec2d853) (leaf 0x2023c460881))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x15226444809) (leaf 0xed5d3254)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ce35c678c7)) (.fork (leaf 0xda1942682d) (leaf 0xb4d62234))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1f63ac7186b)) (.fork (leaf 0x14227c4781f) (leaf 0x11f637270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x16ced229c)) (leaf 0x1762ac4d83b)) (.fork (leaf 0xda1a432845) (leaf 0x17e2ec1f83b))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x10f195) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x19e32c6384f)) (.fork (leaf 0xea1942a835) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1722a453889) (leaf 0x13ae6e280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 42 6 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨(up h 42 [46, 10, 106] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 13 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(inc h 60 7 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(prev h 49 7 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨(bitC h 46 0 0 (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(inc h 45 7 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 17 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(inc h 53 7 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x14b68f28a)) (leaf 0x1762d459893)) (.fork (leaf 0x2b03603c0600b215824018) (leaf 0x1f63cc758db))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1ea35469895)) (.fork (leaf 0x1021fc3d85f) (leaf 0xe65c5388)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x2bd)) (leaf 0x1aa334628c3)) (.fork (leaf 0x1d61ec35863) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1de3b4758ab)) (.fork (leaf 0x1ba2844e81d) (leaf 0x11762744c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x164ec2582)) (leaf 0x1f62fc5e8bb)) (.fork (leaf 0x1c61ac32863) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x16625c49883) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1da3746684d)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x121892))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x1f63dc798b3)) (.fork (leaf 0x16a2a4528a3) (leaf 0x13f84e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1498e2)) (leaf 0x17e2e45b8a7)) (.fork (leaf 0xfa1742d84d) (leaf 0x3f07c0f01c030040))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x19a2744688b) (leaf 0xf4de2258)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x19e3346588b)) (.fork (leaf 0x1de1bc3584f) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x126e46274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1776e75cc)) (leaf 0x17a2d44e83d)) (.fork (leaf 0x1ce1a433827) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1422644a889) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1c2344678cd)) (.fork (leaf 0x106a0b) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1f23dc798b7)) (.fork (leaf 0x17a2c4568ab) (leaf 0x1428d4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(inc h 44 3 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(prev h 15 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(start h 6 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(prev h 51 5 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(prev h 56 7 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b343a443f5930604921f9c71315790f2654e8a9702590f1e65f81ca87872ca45978c80877f00ec63543bd95ea2bcc09243b78daa31ca1dac3cf18e10ece7608ed687633c341378f0e874b1b9c44543a19a1a1e221cecc09145e25741cdca811a2e29ea1cbc4b906210d56259835486e7281c1b94395a1d60624876431781da0c5a1c7c2f3064d0e3625c85be86ff42d485b8b35166e04b21b9c79315dd0d364af8c0906990da62348cf308c90d9e7fc900e86c741bc0c3907086b744341ad4361911e31ba1aec4b90b6d0cce199911686b70ccc88a43558b9a16fa1a9c2bf19a20aea1a8c9e113b6271a1a7c70d0d890d361928a7686872dcc6a68b70868342d428c90b6866744440c59112865f216442b8124864b28c4192432b8efe346c3c0432981e604b2193c20505750c6e561831a864b28bc09241cf839e31b2191c1f905790c864ff8a0119010c7e3a48d1b0e8d0c76078812c862307cc188431b95962b4463983f908cd0c5e08f812c862b31c44f88d3713dd0ab61568c728623173c2de430f86e60db4090405589ca13b402a8515024d041e53b810714f90c266378c0d11090c1e1628cd9057d0b9e5448c0114f10b960e48c6c85c322b415b42db93e634cc4fb42b995f22bec09242b7940627f409642b598e226545c889ee856717bc2da42ab950e0aaa158c403080a0482156c2a514ca0aae545812c8553286450e8124854f27d463842a598e629840888a64854710041ff8120854344cc8a1429f842e3dba14ec2171ed90a5610b8f6a832f065c7414293832e3a02147c1971cfd09ee0cb8e7c84f3065c73d41b1836239d213bc1b11ce509d60d88e7084e706c47374271836239b20dac1b51cad09560da8e5484a706d4729424f836a3942126c1b51c9d090e0c98e468387070c6fa4241838637ca11fc1c31be108f60e18dee836706cc6e941b98372370a115c1b91b8106ee0dd8db483bb06ec6d9419f9b4a07740cf8d96844707746c9422192be2c6a10dc47908cd08667c089611f05085e7b181571ec908564498895112e22640968207941a284464041e3838a31b20efcb9118da01c463841bf95fa2bfc09241b79b963734055c6db015631ca0dace4b02aa39320d8ce691cd60536636814d0faa31ba0cece851d0e066e0bf8c6c832f39dc0ae8e78832b38e471b8cb31c1d064e6fc81930382070c71981951bca37d47038193038606cc71981951c6a386c70e8e0f1c0637cc0ef8de2832b388c6ed8ca31bb9064e0f1819b038637dc0e08de9037e37640dc8dc9036e065c0ce81b1036a06540c99141227e35620c9c1931acd06560ca8d74836b06d46bf41b1836236320cec19d1b39065e0cb8dac836f06dc6dd419b838607040d981b90376382c7068dfb1bea37946f38ddd1baa370c6da8207033e066c6ca8d971b22361406c8d82840f36943b38da083c7070c0e081b31c3e38847078df91c0e37d46f381df9ba6372c64f8dcc83bb07746c0814f1b0507760cd8d84838737ac0ad8dec838306cc0df8dd6836707040e181b3033e066c6d38da91b4236546cb8d911b0a035c6c141c3837636da0e0c1b91b8906fe0df81bb036e36e20dfc1b91b8d06ee6d781591b6106e66de81531b7d06de0cb81b31b55065e0ce81971b3506760d8819d1b1506c60da81b11af906d60da81b7227e44f46ab41b7832635920dac1951ae506ce0cb819f1b31065e0ce81971b1106760d8819d1af506c60d881b3227a44ec6aa41b38326358a0d8c1951ae1067e0cb819b1b0d065e0ce81971af106760ce819f227644e46a9419f832635820cec1951add066e0cb8d770336067489b91351a9d06760c98d5c833706546b54197832e066c89c91371aa1066e0c98d5e832f35b40cacc671ad1064e6318d5a83230024682800a831b0024681800a83170024680800a8313002467f800a830f002467b800a83070024670800a82bf0014648800682bb0014647800682b70014646800682b30014645800682af0004644800282ab0004643800282a700046428002829f00046418002825b31a46328c7c824f319c6318c7a824b31946348c788243318c6338c76823f25d4003411d92e6001a08dc971000d04464b68006821725a4003410792ce001a081c965000d04063f6800681f71f9c00340f98fc2001a07bc7df000d03d63d9800281e71c2400340f18e0e001a077c6ff000d03b637e800681d71bec00340e98df2001a073c6ab000d0396354800681c71a9400340e18d46001a06fc66f00050376336800281b719ac00140d98cce000a06bc6650005034e003866300090346003866100090336003865f0009032e003865d000902be003865b000902b600386590009025600186570001024e00186550001024600186530001023e001865100010236001864f0001021e001864d0001021632280088103190c004407f8c1e002203ec607001101ee1b4800480f30d8c002407786c2001203ac30f001101960af800480bf0574002405782b6001202ac1590009013e0ab8004809b034c0024043819a001201ac0cb000900ce048800080630204002402b80f60012013c079000900960028027000d008e0028025000d00860028023000d006e0028021000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x162a1e3cc6d078e0b92324c1390abe0cf42528cf909c5191e02081670a3504d609a81a88c8b082c10481208c87051429644cb899a132c09041a198d6157c09c81a1198a068a320c1d303ae049a31fc2f305aa059416344fd98d6012c0eb84fc8c7b1c84230463b87120e2c09046379e263cb231ac2791df918be7738efc8bc33b9c781427184e23b5a2d2c06d1d65168e74c8eb2893b3a64756445f8896169c78a444b84f2169477f427984f2168c774427984e2117c76c4271833a09e4761419d80da09c4757406d849a067474d4037801e00340a7806d061e00da1b9cac7030e0dca220cae509390d3e51886cb02a6211c377834e854318cc220428b8c660a2a0cfc19f0bc107760cf8e2703ba112c71f424d833e09341508e2888a30a7c22845af8b5e16ca316d0b1218d187685990c48c2f42c48624615a1164272307d04d05291836812903a8c17408c81d4609a04640e2303cfd11fcd18167e98fe68c033f4c7f445ff84f63eea2fecf35049d17ee7858f1e8bf33c2478f45f79e163c820cbc1971d9d17a60cb8ecc8bc3389c126419f8bc2067c70045e19bfa38522eed1190385176e88c911e8bab06ec75b45d183763ad20cbc1bb032e3ae2111c2231d3906ee2e88255052609dc0dd81b91cc917461118ea08b97088c74f41c3a23a070a199d10f0665114687f84508b6743f422845b1a1f2136214fd0d5053d16be869829e8b5b433c14e4295a0be0a52147d05d051d16a682d85a908aa41a22d4c36320ed09ee7bf827a84eb3df413a42739ef609ca127cf45049d08f67a1823c84573d0411545a79df6169677285a39daa117e75f82799d5609c60ce8e96849b38f40ee419d8896067413c82711cba38ec126419d833a3a22225ce25054337f470841b79b2206da120cd8f036d070e15081c3048244a20e1c1c322610a86150844b0482449a225c1c3225d0a7e14f90e908a6437a14fc39521e50a7614e90e708a6437214ec39521e10a5614a845520d90a561b1907a851f0a3c22a906a851f0d8c83c427b84f60a3c10c8f8c851f11647cd427b88ae3ea213ac27504f608647c5427b88b23e6213ac4571f4d09ce139827504323e2213ac4591f2d09ce22b8fa4849f0a7c12784c91ea5093e22e8f60847b0a7411e84c91ea108f622e8f5e84570a5411584c91e9d08ae22e8f5c8447088c14781bb1cc209d2111c19d1d1907760ee827b04e6093c72f41dd833a3a2a0dbc23d089606dc11581dd0446117a20bc153016e105a2d0c15502f20514094459f859e04e411b459982aa12dc09781288b2f054c05b8096871b17341c644098e2e10222cac153069d069e15e8cc90581069663581a5196e069a2c9c5bd19ea16e22c7c88d18dd16364448c6e8b17222c6374585910e31ba2c0c42518e515fe0ab89388af7057c4bb456f93de31c22b6c18d0c7915960ad870a8ac3299c639455594ca31ca2a1c1590d6d0b6e16d8c708a7f27e4638453193e631c2296c1550251109e2138c728a4b10a4639442d885a31ca291c153012d146e0a780368a1b072c6364503831216820e3c1c718d906ae0d58c6a89ff069463541a1834231aa27ec1a718d506a60d48c6a89f305543dd44f3831a314a278c19118a911860a986c484a7064432541bb84a606ec720823f9c6e1e5471c41bb88c208fc2308df9037638546fe823d089606dc11581dd08be088c6c78c951b2108fe7078e13047d13be81383c92051068e0d18c6a89bf23b436c874c89b72dd469c8b6c88bf117c6d1445188a2441a26cc451220911862308e2c836f06dc6e7444b8896377a269d0e11726438a032c13700ca08da1f0cfd507c23f5a268cf0d11363c3a267d027151a40a2264cf4905f23d1a263cf1b1e3a3c347878f0119ba3be225fcfd5140a3f5a257c88518dd12b615885c088930adc224812c8957189c16341cd839a31b2253c46b19d61192252c33d0bbe1392251c33d0b9a139224bc473091e11ba246cc6f0de60c22245c57d02d2151a17cc2f9123231ba244c20f041a0482241c495092e118e379877e84871fec3fe8124838312e42a784e4836b053c33a41b398de1f4444a888883633f541f88fd6832f118c0c9c483032e06c40dc8e67036a064c6fc81b31c06090c0ca8e168327090c0ca81c11c3638c40c98e488907067474844639d463a5212ac19d1d1d06e612a846308c238c40dc81c11c39118e72284611c56388c7218e39196a38da230c1b91c3208fe6fc81bb833e37fa0dcc19f036638120cfc23f08c2118c0dc81bb08be067a231c1b71ba111862258de088bf117c6cf869b1b41117e6388c6d1b4201cc6cf445d9eaa060c7ab44599f1e057c7c844579f3a115c7ce83851f3d115e63889811f3d11568308ae520c5114e86b8b8521b1114688185d122010906891818d2249070e8958191225907060d98e090386112c0e08de48367090422881b7036511462258de2889f0964637444d89620152225cddb0dea3772224c9431399111e44b8895056d110e0ab8375066a0cb2219cb751a762dba218c48308f20edc3a644238e1a1c3c0924421883a22bc190441f94be31ca20ec8b1116a0ada207c783081e106e3c7812c88331254234441783e2025a20ac98f13260492209c5150a2e049a208ca0b142a04b2207c78301d21dfa206ca6118e50c5e540831714ed102e13581268813) (ReplayFast.packedGroup 6 0x1604021842c933b267411549ff933a08f24fcc99d0bf927de2ef813909c633e427249f595e227ce5c88b7693df0bcc15d406b80d6146a4f6c06f0f0527a6167897293cf04e4167872d014608c24f0c71111da23924ebc5df046126f61d88f1693733f547eb81b10ec926ce06580d10ccd26ae0af812c934f3f542088fd693431f4c27c499f970a261c5b7499d9e720b8c79b45d58baa3aa4758493d927a2e44638499b8e361952013c02b004e06aa4ccc2a30cc107663908725024907560ec81d518fd265e3668460931329dc69f8a7893071224484852c9303125439783688bf70dbc2fd4977982213c24bac2cf0e5a0af24b9c1ed0ca525c648887110f0925b66208243122225a638888e492cf077c0f14965815208c22fdc47908dd17de2fd85f71e1a3c3c7828ef919ba3bda4a8c74b01de1d224a5c2d104e707e4163422b845609ca2eac5d51d95251613a8fb8928309d47db493d8b1231b2171c2e318d5193e3278c70916b024445a4135826a31aa383c70718dd1cee4c2873a8cb3189c32c46cf907e1b3c31e469b94561a6a2d1c5cb0b450c1e17c8911060d200e4018c6e927326644cb8124926b08bc09c8c6a924f4124147492195ee2bc42db491f80de146a48ec6270b7524365f984f2921708143b149098982130c090460f8c1e1852462c8c5099e31ca039c07318d9241e8188905908e41142d448ff8086013411a48f79096212409248c5a04e10f481448c39faa33c47eb48c198fe15cc0ec82e487eb26241fa48bf8ff62bd45b642b598e2257c15a48bb98d606ac64b81a88cf720e4378867a91732e4411048818e321b2c41c8880916b0aa434f4385870a26046384035846200d411b48b398de3bdc2688f011e2d06b60eb81ac881709a420548b187f2174c2e048af8bde07cc2c948ad98de1f6407b831c9117289c5158124910328ac3788460889b177c19d844c898f3c742638ef71e010ca607b858b065229ea391c2b90e4521fe422909890fb02ac213487b8676049a43cc911095d21d647686d90e9121ce4208beb17c121c64268c0b17c121be4ae857e85bf0b7c118486b92ae29ea391cc0917c11a6e391865e88371e3420d404f8462013c11a435d8b9a0d72039c0730d3631c2434c33909c5219e0228171034521962e9858090c72b1c5678c8090bb0cfc400857e844709047548c6d18d63a543aa82231d623b1235bc4d30d6d183e3f6860e8b531fb42d445cb8482172a139c71d04e5216e12081b708be3cb213ac71d04e917fe38e85fe90ab090411145a5836e09042d245d58482175231ac241036e18d2225c241036e112a138c241036e09c20cec241036e0672126c241036e09320cac241036e065213cc241036e09e4781445189a611422d6c4d30b5918563938614851f1fb414748478e4e421a422c727211120ce38b871b024920c656784f2867f251419f8c72905f068c01881a8905b05dc0bd8120901b0ec478d480b82fa0bcc1614809836e09047548270900b2b5c55e48038b0a3494257480192f225fc09247ff85a2189c0d345e992fa2dca0cbc2410bd21ffc75387ef0fce065a3ffc5d1032d1fbe3aa8e928e4f41f457b907e8483396409d8e5a836f06dc34682408e3b1c743938c728fdb414c56890508fcf088c2ea46678cce31ca09ac1d302691f8649d89510afd1da63b48b228fbf046c0818a788d3b1a7463747d98f0a038c3bf47d78f1e1a1433487d59a1e1d2a3e5c7910f2632023e4ca0916f627323e3cc73128a1b6420647c5825a1a5420747b78f1a1b9c3c247b38aee151a3d5c9cb139a1a345c281a28b2b1bb42ca479b92be2c9a3ccc17d0f2f0bec1a947838d1a146c0b88c6a8ef71a543b84779808a146a3b8c6f306551da60858b1a80bf017c09347678de622423b2c3e7024d1d8e2f785c08dbf0bcc37c40ed94ee1b7c54080ed0259111e60683a58de629da0eed0c121860d0485090a8833f31bc15b8447074906560cf819503b91d5675d81db1d7913fe63581270c82011c27f46bf8d7e31c238ac71518dd1d0e37781248e8322a40964737970a1cdc635473f827208c239dcafd0e691cde09c84ea81ef162c07b84ae8e6b24fc2bf472f87060df409042018402080c090472d83ea07dc090453198e214c469882a68e571a5429847279ee20cfc7b9471d9ee225147b947158dd629f4079858a8d57144c355470b950203b453b47099e1a22cc7874707981a1bcc24680f70b151bf644986fc8cbb31bc44a865c8dff04b4155895315051bf644c8c808df7407c81a46f982fa0aea370c06f0c8d1b7e63889531502046c29f46db855629f2361cc71056e04b44a9853e8d8342b486046bf92be2e4429f46b78b5e16b419985b10bb60d6c2ee46ab8a2231fa354c89702591a961c1837d09111a8e2358ced08cd1a864e38d2f13911a7e3678460863b1bcc53e8107063a1e1234ec8970dd6162a33dc6cb08c119ce15d8cc7058119be33d81b48cdb040407c858e8cd71e2468b87828cd31a143c7874e8ccf0aac09689430ac119963c686e90f09198e0fc86618ba616da245c5510915197e37784608c9b1934637443189021e34218465d8fa2163a32dcb9509e11966102863e8caf2dec5bb44ff98d613fc65c81aa8cab19fc0da465385e60b1a328c6d50f1a1d32327c12d056e255429f464d8dce225c1b0c3611a3e))) (q (q (ReplayFast.packedGroup 6 0x33866378c1519c133ee4a08cfa9a9f31bc6a3cc151316293447b8ce09a83237c4718b6c9a7b1a143c7874a9a0b1c6c682436186c231ba551c6f30b1519b6342874a883f34fc20f458f895e163c075866c8ed325f4551466d96461da4336812c9a7729f46988a7a960b23b45824d2d988e1ca43c44d278bc62fac59f4d25856e2d2268acc71056e193c34a82da995b0bcc6564d0d91d21d32649cc93134d082e1058596994b1b54652442198121082678ccf10bb93416565867f10e9340e67e85b69a032bdc54b4cff832a127267dcfcd19f33f8c6774cf78ba602a411a4cf5906a27825edc16517b50efe7718eeb0bc20efa39dc9590e75304e60984f0915f12cc2e788ae8cb7304c32d49978e2e265a679c2b1094d260e00b80131305279e00a800d13cd107657a883d08392ec64bf870f176127e64fc85fe99e32e742ed4cef969e402a2eac5d516c527fe79889fe96af3b1c5ab410b821631c24d9c0d3136522d604388b4889b008c00d844c90bb024c04a885c95db12c40b485510f650826261820885d3184c174473b94461cea2e3c5c715d900de0b8803699d70ef46544ce18fa621e266ec3f908fa1a8a43ccc6f0de621e2521c7cf147a03ec5214cdb8b9e16da66cccb7161b0de45864cd78fa62f0a668c6f10d3d27a60b289e8998f035c2b74b0d82ce2c3265bc405196d32e641a88e4996f0ac4484820894b33c5c31b45c78b8e296265ad013203526761fc821a90b7216c4ce4cb398de1f4c41b858c9963173c657c9090b6d314681a8c50995b0b3c51a4bf998e2257c5fc4c1d859e07e4161478995b230722b2c6e90ac9103e20d8789081d21ae60a86a9055621aa655c5cd0546248239fc5cf0e7d307e30b8c1e995329345fd812491fb2b2c5bf88fc994f242459f4ca595161582651c36f083123f647e890c993f0fe42fd43f3987e261c56c83f2991f189c6474bd595821c4c5ea4c8f840a29aa111c22316ad171e6478f168abb30b45bf88fd10610ba62ae85c7090a0ba42b64c998ff6090c5268734992f0ef426d4871988221c264ac64d0cba04b2649c15d137132463e58ab6991f134477c410b92aa042c592420982c60822646c2050c4e2922645c2cb058d32264848a96990f13a467d84e2888724242214bdf97be1d22642c36f18e126f67e48c78877f2bb44de4027877e009c28d410b823a042a641cf2f13fd31f63e2841b0741299e09c8a6698f73b145ab4c799fbe2e4a63bc1fd03fe0482551cacb154531d65b98d2316ed31a63078c51924e3082626c3b31dd9292e0f68a4a917731ac167816511752bb67768aec90cf219c6354aed9dee22cc7808aec9893383c711823f0c69310e2e781390abe24242724c238abe2c2a610c61710fe307e36086b697b70b3c0fc8bda977f14a4295812695470adc5df441d8f7e1f3c521420984122a8a170c41d05c1307655f898715792fce5f98bf11901306609286cf8dde1b3a608c3e11f5521ce5788c41181221ca5fdc93f10dd2fe620a8b4297ef0fe45284bf595c21bcc3c2452d826214b25f7cbb718d52fb64ab839a932f212c4cb4bdf81ce1d325eecad11582119a4cbc6f1132d2f6e17d84aa97b307b440544f195c613c2402ca1710091f163db87c497af1b342ca410b82162eca3c4cd170f112f5649c8ad915792f0e60a88b88cc30fe43304bbf8d421a142244bbb8e9e1a340d14b49969204b25dbc5370a5e2c2a5a2cb4502492ece63882a71a1a14fa5d8c6970ca92e9e4af8ba69753170c2f285be974f2b845d2c6f3182a26225d1c5b1172d2e862e185c718fd202654c8df910111ade56f86b690b737e454c885a86cf2b741b345a59bf2169231acdf9153218d2225cdf91532112a138cdf9153209c20cacdf903290ece54c83b284f32a646fc8278832f2a640cb8b9f9dbe3bd25cecadf06652e5e56f835a97272b747fa4b6395323b725abca991db52d3e56e8ff6969b2b2c3468748900b26444024b4998e225543278d0d054d2d1e6388ae10d2a1b0a5a2c3bd0fa62c6a5a1cc7115c21a5c2b7442192be2c92170c42105c20c8259fc5bf19ae16da59ec71108361d4a588c49508c91aa644a86a8806f011401b412f825e14b2586c04500d52c2e09c8b098b9e1392402cac1188e1c7c4024b05988e1c7c4724b038e222b8433287c496030ec477b4aed9e323b8c317466f8d2219ba31bc63713392ba67df88c31f812b7e8848c1722152b767f58add1fd6287c7f64add98e60ff47f64ad39e0e131a55bc74d1a121d42557c2850502049a554c16b18d92a8e0978642953f31cc4a1841e95333b440fd8ed2901b31bc77c8f0510192a5e2e683f90b6d2a46240846694e3188c1aec3f906b9292652485b494db13b465e84e8948b2b2c52241c1867a0702535c2f50ce5299e2e7823694cb101c2324a618262168252fcdf91c4608fc0ce4a4b970a31ac2cf8139059e0594525424d9bf2093252cceed1e0226f252bc0ab0e9929564a08fcc883f31cc56586d9083d29462e684b906ba335c2df4a4d930a262c0924a4b905e102a524ccfb0b75291e41e883f0249093611f824c948b19fc4e54a438ff613e251ecb211a6a2c8a23bc48f08ee11a251dc99d14733c5c7954a3783f212cc2e7803508261cda51ac1ed058921a663582cf0272167c41781a9006a015c2098869024d285609784e49403) (ReplayFast.packedGroup 6 0x11ec0ea8c7f0ae60b926e9c8ed1ba5389e2e68b3e9c4b21e46dc81fb14e1388609282431341387e0be87b29c3b256c517885d95c20e92171cc710972023c04a8c6b0aa20c9442e8b0a806702ac01982e3063d386e17c8911057538662a88b0a9c2f33e46778e1595d23f226e1cc6b059e370a709c6250972151a126c24d16ae3846754849c9bcb379463641a598d6157c0d24cad82ca32b2706ce071019382e2758ce509cd38266378ef907623c044ff4195832a2d5c7548cfe8b4b37fc2d24cef9fca33ba6c4c9451f9d065e6c481969c0f175477846378baa065a2d1c8091dd9093612685a28b9709342e54195832a168a138c2710c6d21ae44a886a9bd300346f4486f95e621ba4cfc551133d36be24a8dae90e32bc4438412f898604ba530c2fb14c137ee0b18dfa9aaf023c6ab4bd7944a2f5a6f7c0111bdd18f6376884b0c7913c661e84f08c9b26143264e05811a3552266c08f099904ae0bb812a99a320e46684e0395b2222c55e4e01946219ea6ffc1950b95225e6378ef709a2375a2b2c8970ac937f616783229bf7051c2cc42d5959619fc16a4d3b951603a469d486f931e21ba6fbc413177e367a6cac33b1b2a109a6fac48b18d503b629f80ec9be7189c66e4df1883a0492309c61308f611aa101c09d01660fec10185229aaf02541928d568a7f14fc2b74045824201141874def802a0cd46214bd790a62f5a1b8c3711b7705f46dd4ded8e3e21d23eac7d50e9d37ae452826f18dd37a610085969bcf101c50d85b69bcb33140f14de39f8231c43008607182225026f0c339024d377e0b28796954730345514ddd8c561e62645cad10d450bbe1778c8a9b3724f463a46058b6e2bdc25c8d9a8c0318043028ae91f99376e4cb8d5a893b093424e478b8de62b843c54cf3961a33ca1aac3f906a937661fc891c9baf3c1478d4dd598e23efc25f89bc9b8b31041218dc49ba71b643a94dcf8836373a6e8caf7029a142458f4d1598e225f468a42db8d2a0b6a516ca17145a31ca6e7c8ed1b8128b65148a2d0cc514fe072853e9b9b31bc48886f301ed1d9e48887669b97265c5a248bb804a008463581330c8222ea2b2c6d50ac9372645d81d718d5232646488cd09b5371e2f685878b0e094a607c79315aa1e1231bc635076218da278cc0f122a2e3c2784967927a259a6e2c4151b39370e09c882e90bb2be44ad885c9b831b4c55b4dbf8ffa2ec26deca310cbd36ee2a7857d0a8d36e6637884d10f11a6e365869a9b6f153c5f785468acb1e3454585649b6b305c60685bc9b67034406580d3182a2fb25a6ca1b143e336a0d1cb4d034506b602581ac9b6310745f64daf95ca1bcc4b84dada00e324c63c4dab95c2118a5a4cc1718122922326caf31a19067e638864d0cba067c5a44da998da073464d81ce9b4f07e43ff4da588d22b945d2412f841a04ba6bbc0a91aed2e565c68b950df9368e1bb894e9b43122468142db94060b6a395cc7114061caa2dcc5cd096616e26cfcb910841298617c82f314c21dfa6cecaf11b372e445b642b586de0ad2681cd030b7509ce16782729b33305c60a839718dd365e57e81bf0d2e13326cac07700f6138a684cd091399364e0b487b28b3f173c0fc859e85c70b8c6c8c8ed057936262ea88551d29353e4c28d4e97ab285c5ea4279909a25b2138c27104f135b60578d6c9aaf024c6ab4789942e1e226aac0871b1113360438d8a8257003c09541fd899a07f2668ca1d19a132966528c7299eb244467a4d0d94322fea4c1ca1b10e5100600789828143100405044bd897a07ba370c3830dc12fa64548d548abb2fa42ae4c13922e304a4cbca1d132d2eee50e86ce951f1e4468646579716195a0d4c74d05c62eea02fc4eb00be06a2252c1390abe12921d2cc1507490dce5478ad506e5363e25c848a8a87280c2a141d588f611cc0ea49ad93620adc4d6895080bf20bc02f4d8d8e36195433f83509a1334244e44d8b9316090c4cd4d8998e22e445fc4d87965e1f2a6c2cc730ba60fe42c04d2d942e34b26c1c49508d9281e5038b70998b33140e34d8195ee12e42f4cb910bd1082e60a86eb13110286050820a9aff31bc37e883506c135f665a90369af707b40bb8d798262190a4b2c2d10ba607e44b24d7783f2174c0274d6181561602132c14b060209926acc2f31ab1281e6a48b6e842b3584503821485ab0b8c16a8748861f0484187882d123d35d636c8ac10e9935ce1c2898706d1171e0b28c6a877f2e140d44279849a172c7588c7b1dda09e42e383be9ae3173c25985b69adf31bc48887069adb032c3428b3c85bf027c16f4d6b893212440ea4d699596102249ac8ed0bbe029c171893487e72b0c51483f29acf08044f7485b92fa2e142a889f4877f09342e58eb118f612741d983bf1dc6112c42d8b010c6d359657284950cc9358e07b86da9ac31bf4504821499731ca465c45b98bde16e216fc13905bd357e56884669abb256447b4d5b855233aa65cc911197131de63b8cda9ab31bd46ac4bed85562fb40964a618de631ba0f7c1ef14c1253e0be862b0a8d04f65728495115904ae095813d130515fe4a7857e98330aa460c4d298b0a16346948c6e9ab331bc2f7814b089d118e48884629aaf0ae443741fd82f207f40a3852c93ff3c5c4ff4d55914a26ac5574c978486325a6a9caf716d935465928d1f1641)) (q (ReplayFast.packedGroup 6 0x3492153cc71054e2c9458d80f9135909c6313827082132adc3ca810893ff3c3c6f58f0c8eeb0b8c3ba81b292ef30f44bb40dd81be037447249ed988e2f52138c4b31c8d00ce388862704e231bc019827300662b2c71d8e4304e231bc41a82e3182a1a740968943132e385c278864d19c234b43798bdd10c3293471f8361042a2912139cba718e109c63138c6b032f0bcc139412f9586322a019c627025e00cc41f8c731c86065c637888104e221844f1c2e318de305434e82b71383257c5c8897d17652186721870993c60e044604271832e31bc60a8e43006620fc171812f0d3a0adc4af8b9112fa2ecc019819718de220441f812f183e31aa0cbc12f00661c5c63988ed0e12065c019822398e60d3c716419793fe31aa097cfc118e200cc38b86cb107e054c8098fff18e6428472188ed211a04bc41f8e4305c61c22097c70918de3bdc2688881182a3804378820b1d5240f466e869d21ee200c7d581971c1e038c4d3837f029a17e42e58c6b1d2a088c3aa81651b1e1274703812f2192313444b89811e0227e46248e4f0c0e29641384709907e0fe447686cb02a61a6c1a78cdd1916329c244c31f070627b2171cc6f182a1972138c36710f900ce38882e3108231cc1fc883d149a1734846803318d6394c3aa81fb18e621041fc8b49152e130c53890c921ee20d4637903d20263ffc72188ed18e23f0466e8e0f1c52172c71186371c5e31ec7038e0d0bee21844768c7303f620d46378841152e130c6388e2919ba383c11f875514e240f480990a1015e0334384837f1afa3a547d588351df2215431b85f9049a38344fc90c9108243dc6378fff1c4612246f1836710fa3aa413848619c663eac4fc8dcf134e181c74a83670912295467c901f0c1a183c52b886101c526fe4e089be9b9f03446e74e3398e60fe464f84791c6638c45728d650156038c55b83c9025a1d5c7204e29814226026becc7318d30dbc4ce487d9f8231c47ff8fb31b123f2480f8d7d0c1a31a2050c3f919160282171c8ed1c8631cc43e899f18e225f45c883f90b9a12e41718e03967e0e3460b869d0cba2d1a171cc410e220b8c628c24311c9267e6c78c6a90fb00cc7218c6b133e2e444be8c5110fa267c4be8b9118e631ac6cac8ed13fe1c6c6a0c3bd1a8131466378c150d3a19745a38c1f98e617341fc897d1c86230460f86a58d4a248260fce43077731cc4be88c1077631bc60a865d1722257c0398c751aa22f0c5bd8b7f029a379438882fb16062fd42788d8693ff17341fc897d1722257c1028659169224846f88c75135a2eca4cfcc7110fa33846398c7110fa390c7e0803318d61d54864908d20262934460871106de3eac5268c7307f231bc60a865d0d3a269c2688ef7207a3ffc85088ed19ba383c64585cb0cda18dc277837f025a17e474a82231d5212747038c4d112e3c044fc89ff0c0e29541b38cf90c12407c3079035124e21fc60f90f7188223944cf824294af4284277837f18a1267e49d8d5691830fe46378c1511da1c447288cdd19160da43368ae51b5e13c464a86f312ae0d8453c87df113204444e687c916fe1f2a43ecc73006631ac72188ed00e60fe443e818f8ff6230467689e1188205941798c8d0d4638d46e3818e91831fec1fc80730e2223940b282f318820da42338e35191a124c0c7c2cb031d21f6639803318d617341fc8e4300e6293443e820399da0df41c186450e22248466e816505e61a8c3098e3508e60b2c6e3820290fb293463985cd07f200cc6358e430ebf01cc3888497040a33740b282f312420da42338e35092611ec1658203840613c4476816518e6157462088e50cae2304121818b073a355c648843b067e21f2101cc8d031f179c714403398e6392c420883d07ea20d463781fb15861c7c7168a9715ee31ac0b2818f0e3e31cc623816507f22a5c57b85cd158639140a780df01ae329c4cf82030cb200cc71a418f988e01cc1e3893d16da380a019c6410066063c6ca40a1816e02843af8a570a45392e561871f1c862c166238e4b130e2c14701c0df1c0538d6102865297bb1c4460a88351c8610c42028403080e36cc5ee8e09880a053c34882b1121235ec64a4bdd824a31ac5ee8ce09be3257c5c88b2501f222e2244ce23032a08fc52f848897bb082402244899bfe383472687551d26168c704443186de1b644768a9101c61a8c2538bdd08622b943a688750eae035c4c4895712ba37c4096420b9ca231c45c883f908f2257c570899d12fa0dd41bc853f0d7e122460a895f172217344908d51178603e408e812d04161bac71a8e329ca707ec46c88dd0c0939461b786271339393e72684d113fd39366268e089c9720f43fd8b049b1f0e046b0c6231b1d26fe63989bf08f20cf46b08748883f31cc565833f083e1f1a724c9c110e9391e1fc85cd1215391656189871c05329e2e68ca69c87189c17c8c6b04e705941394e4192ae29e26afca911abd36267d98d889abf357c3a4486f943221ba71ac3c914f1038e0718e349c7f2eec6ad4e3d883a04b20b5c16b02d2367270bcc3511f936266c48e16917f2e4445f4e3b81c603846e9466d81c619b250ac4c3142938d607087509c6731cc19e85cd085938c6639833d0b9a16026cacd9518e538be707823f0b4938b63118bf69afb40d46be88c51b59219605488649c571fec5b74e2988e6) (ReplayFast.packedGroup 6 0x147c0928c99127e274c684405f826a31b418b8c7318d6177c02f8b8513ee0cec525405f804e1eac02f8c41065325f44fa4135862e12cc3d58c6f122221343f086f3004e1e2c6b78ae118da0c5c635816518820b3c639805f1b7e25f409c85df0652024404a8aff1c5609e45c28737105e1454557893502690ca66378c0d064a0ca471a405f8f5631b418b8c6b18e612c40b48551089a389409c8c730bbe31bc488884d059e017c053822f050a1f865518c6e8f57189c636802718d60c5c3f0897d02ca0b3c09c87ab13ea216c6e18a368fc3059472083891cc91eae3188e548e8707e40d3451f959631045128a23048610cc28f81be826b059416781351b8621ec4fb451f92fa36341a141fd83fa12c43118aed1b260e241c5840518ed0c5e3138c6d062e009c25e8dbf0912397225ec6271c990c5e3138c6d18d623a43a1831718e60fe425e8d4f004e147c48887110de62fd43c8876915ee198a3b4cc0f182a257c4be8b9118ea37c46a88b7f078631f23a1c31718e6266463543bf959625f43b482b7077e1eac0ed89431376150c0964317897a2bc4013897d1722353c53087111b7e310463a8b6d117e2b844af8c09084237c43a183250fc2355c18b8b03136e22f469e46e795c239844fd86e70e1e1a5c3c6878693f7302c578897d17222b844af84211be21bcc66b82b713f61a5c34a8325025a047c5414a61804e31b43138a611ccd34563858317056e1a544fd4a6195c239842e3c70f0d2e171c5308c1d983a31aa25ec02718da36ac25e8dab18da009c734871118d604e40b4855103522b846048b9115e237c46c78d14897b188c25c8e6b174e2b844af8d9918de351c4c484bd080a1ba43778b9112fa36fc31d8d5b077a2c6c6fa80f581ea290c0854e6d8aa231aa735c62302fa2e9c637838e9cd336ac0138c6d174e399e6378cad18d5150e3c785429ccb0e2c4ba4dab98e6393c732871118e631b46a780271b5631ac712c62b13d136ae6378e250d2e36aa712cc0918de389470e87d30e8539966398e4f18da05f4013862b1a9e2b845788c6b195a31bc1a98e1d19ae1bcc73082f908461a5c3bf4e6195e2387466b87428a871a542a14e5f9b9a1caa6a7cc6d0f05351e2e78c6f0c4e2cfa4bbc6230972198a28fcb9115ce25da03cc55909ca13ac03c851f024d1e0e5ed8c6a891331bc32687831bb506ae16781650355068e0b2836f00de1de2013c62703f212246388c6d1caa31ac6c780270c9a2b2c09c871118da27a42cf82cf02ca31bc39f83070de6265c05582430cd2068c5c28a071a8d068e6378dc31cbe068a3c1c8f719c1009e6388d4f18d639546398a9709860fe409c87110b9e31b44f4859f059e05944f3812f18de1cfc1838cb10e5e1bcc055806f004e1e0c334831f1cbf2fa446383609c9b322463547898e261e226a7cd4f1b7a31b46388c6b10e3363c43888e993d231ba464c7110ffa090c1978e4c90e319342788af10e22286c3798bd7122221c413c8be717c623a44648bdb1716303c6404d4f98e612246388c6d1b7a353c72ec9e918d536f66368c6b1b370b3c0d34d4f89e21c445788c0918da31bc6dc86f3109a24440a6858b18d604e46c782cf02ca299c4eb88a1115602ac6de8d4f0cae218c3348be903ae019c1df8d9b0a19122663584891caf2b2c16781f90e7e02ac63681650c52322446688dd0ca6338418f8c6f0cfe376a644c1651bf912266358e5718e231cc2e789e7059e07e439f80ab18da18a44cc88cd07f2322409784889caf18c46208e5598d6378616781f918da069a025c04b059e06822c7cc6f132e305433f86851bb60ef43e9858e86e318941b840659bc204dc0328e0a86e312e41b841a995961b543c681a89c9f07e453846498bbe1922726c6cd1b7921a6315818506a5219e433872d10d10ca606880ad18de303419286eb0e2a34c419449998c4e2662725c3f90c09391e1bb899c9bf7189c6fd499983f2177c6fe89e702e205b4484899894773c048038a3b14b139063158aec8e5731c4570872a92271f4c40140dd81ba369a477d08d1c81196e489865a81bb31ac32c88ef18de20d46708c4701ba3802722c95f10b9390684a8e208e872b843a1834c8dff0aa437f4e21a11a38840ee85ad174633c4228862d1c4e0d048504e35820e04b24acc959088d389e43f861c9c4321fc857460ba03e182a31bc6370bed2e8e87b8ba29c031c4c7224ded877a388245ac83f11690b6e16d8c7092ef244c4bb486590ca31ca6eac24d0b4536962588c1f8aee307a477c8ef1ba9042e29f810b025923be6f6886b8c4e31bc5d38c71106a1bcc4888361182a33842788bbb10d631bc60a8ce10de62444240836f0d4636942348a1f12ba076409e486b8c9a38fc526824303b219bc64a886b12ae250c50f8ba519162b543e48d7f186a23bc5bf890c8f172444388878a8eeb31bc60a87749b27154431d8d929bf707e46b84ded9bda37ce6f98c729bdb31c44be8b91033e375632c8c6a833f31c457082db18de20d460a819e94b33eac52c472b8e561b0a3c5c6950f1e1e2a6d1c20d1bf5037647684cd1c86037245ac717116934965608dec99f70fe47134109815604220cfc911033d307e2a78da297bb3eac6388fbf097e33ea5eac1d90cdd29667d98dd494af305c5244a458e2203346e748b798e23c3478789ff116e)))) (q (q (ReplayFast.packedGroup 6 0x1a8c69e812d18d604241b989570066075660b8c3d186a075446b816505e619ac6d48791078637422e3cc7112fa2e44522872a821312541808071021226022c7c2e700d6009c28f857f85ce238c035451f986a30f463986d9159623b45ef82ab09be106c1b98a8f153e255c4a183c317e628242bd44bb85ce009c637883500d63104476862911ae238c25d82db95ee2a5c63986d915962f7c16d869d0b9e36d225dc2e700d6238c0138d23188223b431484bb152e17341fc84b30986376460b8c6d006613f40978c6f106a235c6368033075b13344718c4711da120c6b983690e5e054c1d688d7187a30d4637883519c21bcc1b981251afe24ec3e444bb80d60b9c46b88e3004e18a46208c731596137c47686d917be03c42f18bf109750b6e63982ab15961b64333812d05b6379a27ec4b318e225f46c08b9112be0a9a25dcc731596009c17388ed0db22f7c26f887518de20d403582a5987a30d46208629148a106c64889430f922d443338a1f1a06163a078cc7315961b646378835054a1aa409680f101d215542c5840714ad0a966398acb0db20a9469f8a9e875b34f464a42e798d601ac0fec6291bc101ae6358c6d026a009c0fe82e700d621046b7406b804e07f4173806b18de3034638897d0aba210452289110f16397c09687e106e62e52173c62703fa01ac6388c6d05ce1b7c1d68c6c894b2bc46f843ad92fa0bcc3138d9d02fe3072173c2e700d631c401381fd05c30d3c63786f315c230344be855d0a2a04945c886bf1966304c17042e780d631c4636862715c2171a0fec62703f90b6e2f18a9e83fb01ac638897d004e31b416d81fd006601ac1738a71094a009c63682db03fa01ac1d682e6894b31c44af8c731a0a2b2c36c88ed172210743268531062a0aa46ad8a471066102434f89a914de15821d6cc71006629c46398acb0db212e44768b910a620adc6cc8b4d194a34ec4d4874683fb0b9c63681fd18d50b9e0358c7112fa009c16d88ed18da257c5c888bf05ce00cc2668531062a0eb447686d91596356c1548d69116a26a44d88a6f18ea34042b043ad98e6173454b83f90c0a2bdc5a48b7711be0a9a173c4b3152e31cc6828d5b1bb622d46ac8c6e85b731ac0358c7105b631b45388e6b18e50b6e0358c7112fa189c16d85cd1c962aa46fe42dba026189c0358c7112fa4324013908d1e4612fc7df8fab1c1e172c6398ffd099e0b9c6478e23047e1e245708e95207a09346ea8e0715a618dc4fc8c830c0e2f741b3860b0df6183c49388ef17222e9c16d8907116e3be451d901a85cf31cc03582d598e209e65d38c6e80d70eb40138279130601aa13ccc6b075a01ac013827905aa189c17383f91692193468288ed15961b646b68a451b623062173cacb0db226cc3268d0511da2b2c36c8d6d148a38f460c42d58c4e101c17384b9070229c4693841f05a90b9e68282a9083a193450e8243148e23f464b8b8b171e23b456586d90e2235b452289e109be324409687590ec2255c17343ad98d609e4313867305e631b216ac1730aa22fbc70942798c4e01ac01383ad04f234142444279804e31ac6368c6f182a1bcc0b28cd10db2069c70d82d504f10eb63888dbc84f3244c6ad406b80d631b44cf406b80d6189c6de423b98da366a035cc6d004e08ec1d68027047631cc0358027047631cc1fc8278875b21044f08e4280d731ac1048aa90ffa1fec192855d10820fe44768711069e38041218a4d037e055c469827100661c8c278865717ca1f2c648866b00d602ac6f4427998de1ff43fd8325108223b43888d6f069e291413c8a4d037e189c09787d7025a24ec2bf4109816e04242cb4145828a259a11dcc6b18da04d411d406b8e5e2adc365812502ae04846c1806b15a21a343ea423b98da31ac0138c73027231bc41a85d307f21c4448886f319ea0b3c3fd87fd0c4e198c6fd8c151c02130c019858b0906226c1b4823b01461cba0b5c7fd13162dba02fcdeb0e81009e0fc8c6d18d6009c025c13518dd009e636802700be05ac25289110e222b84379878312e21e4427e865b0976188c0258af709661da2025cc6b00960b3c1d644bb95c213f432d84bb0de62b844b8879112221c442e785b71ae22bdc25c876889fb1bcc57089710f2224443888629186a30f425d8c0f0b9e16dc2dd8d7115ee305c6f88b9112be31f41e18d508977101c72244a598d637bc2af81390b9e07e445d82cf02ca372401a8867075a049c57b82c506722e441798c8712be31bc2948d50875b04e42e7803500ca308a19acae5092a03b218bc335097636da085cdf119ae105408541a185e621a20b5c05f004e31b418b8c6b02d61eac39d88c9059e25f46ce81a109720eb470c416b92fa157c09c8c730bbe0cf423c8649094a138c57b816b172213f4570895f1812367c6fb8df11a2a28cc500451595c228bc4ac4317804e017c636863118d631046ef8cad18de1b9c3248ba718e5017e0138c6d062e017c25e8515035336fc45784b303f206a228ac31700be113663983bf87f237ea0d4cc6f0de61e2c57089110b9e189c6378b4d1b6a29dc6ae8d6280bf31b4635805f026b189c4f4405f804e1eac02f871118da31bc4268bd718d604e40b28dbf1b2e0b3c1df8135170a06a21dfcc6f0e2231ac167884d02ca04e473681a9835235bc1df4135988225f4715843316ee) (q (ReplayFast.packedGroup 6 0x1a0a8c6710005051631c80088257180c00441238b3a0022085c59b001103762548008800b0d9400240db86be0012067c359000903261ab8004818f0c4c00440c5861a0022061c1510009000609180008113033c002408581920012041c0c7000901e6062800480eb030c002403781120012019c083000900be0178000805b00b400040298052000200fc005003e001a00ec005003a001a008c01101b6173c042807503f20b443138c6b05be04e439f82e914ce34b401a80ab01ba31c4636813502ca00cc3708c6f129624243798b4d1b6a01e431e803702aa04ac2008a4d09fe05340af864d1ab634a402f824317a900de39784ad08ee00da06ecc6d18d601d409a8278810b0044040cda718d901d600880db03f20b4463983f90ba611f40548d77004e149447f8077024e01d407f804718d501d600880db18e60fe4013896509ba004406d82d118e635dc0fc85d307f211f4054852511fe009c03b8127021a043c0ac8cf700fe353c035c6270cc222c40358c7303f2189c1f9866080d733742358c710102110424f828b054210fc1e48deb01ba0a2202fc26f00be31ba01bc07500fa021463f4033808e075c0d5402798e611f44324011804e004401b8c6d1bba1c440194037834231cc019814518e20044388870f15c218ac636817d06a60e3c17c8c6f0ef63054379856510061f4c3e886fe8067004403580331b4a31b2019c1a3002200cc0358377028a31c4636803718de33442b28ae10215068e639806b067a00442a784790972361411684a2806731b403580111b4a31ac0a28c71002201ac1bb8623172212e401981a118e6257c0b48db7067e21bc0d180110c46065a0d1cc6f182a33446e58243132619520d0c01100d606843118e4683431c4c0a28c7115ae00440d08c73142e2b04311806b06ee257c63684b90a9e264455e8b9116be387c132858e834306843158010834306840a28c71002212e45168ad712be068c0088c6d00d6174c5ec82290381068e1d28c6e83430044636814518e22b5c4af806b130e2e442b78da5006505160088c6d06e201aa06ecc170bde129206dc0dd18d900de008817d0c5606846b38011062e01aa008c027097a004401b888101b61fec3fe824312ba222c56c83a481b7004425e8c47006e23b465c403798d6004425e80370ff61ff46238e00806f004425e8c4718de1c7c06d883d107e24e450381450b9a0fe401b414598de036c25e8011107a20fc4f68c7281b7081431380db18e201ac00884bd188e1c7c63682090c92068c5a481450b9a32ac01b8442828b1a6c38f88ed18e634945608a171aea27b432880e71b61036e25e8011188e2e444c888050c6e31ca01bc8ed05ce1262008c4bd00d6189c636803708f20fe44ce85710d46129c1c28c7115ca2e444af853f0ade1afc1aa80331c86069441a8c1501b609c4171869d066a04b43ef811d0de20514046808f1b8a00420a2cc15077a2c9c3e983250021036e60a8ae517ea1bcc17787df083500de31384bd00d631cc32d883501b605140ef836f092a2c445328775080a100c63984bb0db200dc25e88ed0e222f7a01bcc7309761b6403582ab055a15842f1833f006e31aa0efcc730cb609ca0d2c27118dd051641a86d90c4e23b403587110aca0bbc4888ce1081e0aa450f8e05094e322c24180d710e9036e32d8c7318da12f4035866b01b62e44642814481b701ac25e8c730cb619ac102898318da189c0ef8a1f094e2b9424a8c7112be06940a780db0ade089c01941a580d6189c50f84a7092a31c44af8a19182a260c0d241df80d612f4639865b0cd631b431381df06de2c4432b41df897a31cc10289830db231b463882b5029e264c0ef840508060ac441689091af10ad625e865b18e201ac639866b040a31b43138673056a196c6398c7112be305463683350fa2142a15ac4a719b231aa0efc71b0c4e23b415a81de8ce7257c60a89830c4e01ac4c781a59b960692335cc6d040a260c36c862711da01ac388856505de103c50f84a715ca118c01985ef1491103e4888711182a36cc2078bec8cb7189c6368c6f1cb90ad6035836f18e22b8464682b50bde00ca32bc64918d5077e638895f00d6357c5708cc6828b2e44638893d05e6189c03581df092a328c58883b5080a100c1cf882d028a0c3a06dc71b01b6264c43a84bb18e119260d18cb68c6f354c6ce8cfa8a17257c25e8997182a189c03583bd18ea22e43cd8b8509661464536833f10de0e4409287bf18d6055419a8cf286ab1c6c38b8d40821731c44af8b911c0a30541de810b18e100462e6862707f201ac1aa8da10a1600422c7cdf101d915c61bc8466897b31b425e44cb8c4e322225dc06b15822b343138ca2881f038c207444382d6261c7158e008023004400a8442893326fc035439191ee37b2177cc150b1d06ae0d58c6a84cb30246cc4037806e157c50a8120844f340c15984cb0bde105c05b822704c9069663582fb02ca12ac16b82ef0966157c6d184bb19e62ea46818499092235ac5d086ab034a15c42818391073e119a25dcb0d1b460ac2173c06b15963922035c1f900d618a4173802709761814635857e8c0b31bc41a8c151b99163e41a88950fa21d9a2bfcc6d13d112ee01382e70b8e31b4013858f05ce01ac62084bb07f216e4522857f0c5229242f385ed152e130c62388ed025e) (ReplayFast.packedGroup 6 0x1f4c19387670e6e110c5798b2510de04b413c8a7a864f049436386cd025a31cc1b489870643271c25e89c484cb31bc13282ff12220d4a132c7670e6e31bc132822d0452305444242658ece31bc3798c1514f6221458d8443066a0492108c125045a08a4447418d8ece12a445e8369076d03be0148003007600f401c8033006200fc0ac802d005e053c5c187690fc231b410880ef06421bfc3c1826505fe08a40c6432184221fa43d78c6d0e62084407787af0e061fa463782290e8106366378c6d0ece0c9c1b2876705da1f74190818d0f721b7439c47b998e60da4389897b185e314c5d787b8864f0c9c3d6844312f21b74639836915b61c4c61f8abc8f732b6c55e426598de31b413287af06ca1c0c3ba82ff0f0509964788903057e0bec48c82648e0731bc60587d106ca1fa444488530e810c865ff8c07064225f44e343a198de1f4438140ef98da03bc47e87af0fd21cc407788fd0fd21ebc3b3831f0f6212641d082290e731fec092473198e20f4c1e7858912c21ff21d0c88b15c21ee2132c7390e6221941d042118ece0c7c39b8c091116084468b827912262a02108cc090f7e29ec570896107a5000e0168039007600bc01e803f02b2053c001826517061da41b287af18de31b442d86f3182a08423d4c7a918dd244e433812c916f08b4177812489332e4424c421198de221c44482ff04220aea251cc6f0de622dc60a86af1232221a132c76906361f845c18ae518de1bcc39b8c6f182a1ab453c826510ce128c092812d0fa622fc3f9888905de2042254c97b0e26271c3a5878d056d110e22184a9138923a65408d1914fd237e49d8443025a1bac53b48bf85ce0a2c3a3488d8a4e31fa3eec791103a248a3c1cc6d039e3304172474198160ae458f8d3316450f161898782864f31bc3d78365111903be47889030e82335415e4003807600f401c8031007e0564016802f0052053c63689130fba31b40ac8b83063623a463682f318da237c57281cf05ca0c9c357814d078a21a407788bf00051f76638891518da1f74492c2f306a524565c1831b1161244e0168039007e00bc3f048b1871e31b443480ef05e631b40e782e5029a052c2c4885b025a219c437887b163a2bdc2f983108fbb31b41798c6d05ca1eec2c488b08f171ec400187af0e6e04b43ee893b0f1522fe4af88be8007216c3d88737025a1ab43ee887b1276000c09287f1102123f663688e982960bcc0e748df91e20bcc3a048bf8eae0c523b4c8f10ed122ee096894314d1226e5c1876712fa271c4fe88f110b6226c0968c7301de22ec38f874a917b1ec409682b71286271c639897b117512664ad8499164122ee1fc8464913723c43d886dd12861b54366889a8be317c42de48b7982a257c58e8a790fd21cda45ac7e90f5e2c82458cb8315e21faa44dc125025a1fc41ac489598e215f41e7488b945228cc232487b90ce21bc5904429885231ca2dfc7130e950c362df8cd30b69000e001830c90df001c08e89c290d323c4388874a90cf12ec08189c290b723c442d48658e621ce43c2485b8fee0d62417cc391806245462a435990260d6440847fd963a352c59047fb8fe61ef44084737856a1cda1b2c36506be203a3f5c7f718822dd239bc73702591ee660487b88fd3103c07d880e8fcb31c42be83d08fc72b4456184668fc30c6c3d58769063d1cde39b811b13851f763638265025a254c53f47db9706312c3fb8b7112fa1bda3e4c5d30b751efe60486ad020e0ad409644298852339c2154737856a1cda3ddcc6d0afa0b923dcc95f14ed1ed64ea89dd138d1ec64e28d3713851ebe1aa8357101d1cf65c1897d0fee2dc2399c7330e7a1e123d6c853109e04923d5c8f10e221d2238cc7190e9102fe00c80be8f530bbc174888e84432bc4110478b824a1fc43c1c2e910211dd6637888f1a56221a3b4c90306451d9e5688ac308d11d064818a34861b0c34092473b97fa301464044e989d2339c2754737822204b2391ca7f1a8a29e2382c2b904411c0e60588848e0325f45b846ff98e20f4c67483ce87a70f4c63846118316184237bc49518e11b9e47887f70d751b764bc86bd927e271235dc6891706204235ccc6d029615dc0f146b58fa60492359c1550f821fcc3dd46b192ba29da357cb9b05c91ab653f8d3514f91aa62f98c1b18dd1a9e63782631986097a34fc0b7181a31ba339c3fb07ee048210dc37704350f661ec83df024d085e10b8f688ce3085c7b3466b98ca251a32dcc650db9014663180508443302411046579562121c2354649902e341c40a400b9cb232ec72d40098016318400446398016317c00446378016317400446038016316c004459d80163164004459b8016315c004458f9852002a2b8cc2700151596612800a8a172eac00544ff95d6002a003c96f000d12f64b580068977258c0034003926e000a254c933000512964988002894724bc001449f925a000a24cc92b0005110e494800288832494001440f8fd6001a1b2c7e9000d0d7e3f2800686b31f8c00343578fba001a1aac7db000d0cd63dc8002862f1ed400143138f62000a186c7af00050bbe3d6800285d31ea400142e78e0a001a15ac703000d0a2e380800684f31bdc00342658d7a000a116c6bb000508a635c8002844f1ad400341df8d66001a0d5c6b1000d0696357800683471ab400341a18d4e))) (q (q (ReplayFast.packedGroup 6 0x1dfa030c00300c2146a4d8c8fb13531a2418f499f970a271a4cac68917060a4c1ac498f866e263a4c8cc6d00de31b42c1814b02f6078a4c7c34b065901ee03d843d024d26362e185c08003078c000863a925f24bc4e64099816602624bdc54918fd25be75d81e91d7925ae78688a51e1d1bb637684ae92cf3ecc7e449639d76208475e495d85560e6c35689570dd204b24acca8b0dd229f24a3d0952151176e2ed85dc92773b8c77549398b9e170249bc2930f7924d678688a91e1d24ce5c18b6e92633ffc80342d985b20b3463f47bd8f7a13e2497cd0b139524b60f385028133026429146f985f61be2073c0e701c21e02495c47d08cd068e40881a3102d24a65be8b811901248e1498b6e8d834264360491b84aa049a48cc0e503be1e0248ac2fd18fd23f67758f00917b1a1c45e48df9706271a45ecb830d4122ee155812d12a62a02128c685138e09440ef8d0f0e9d22c634389c7044e204a0d2c9c5034a273236bcc73055a0aac36b88ba8ad715ac2a348a395961a2436c88fb0e9109460ef81a50e95092e125825103c52286475889d11c9097612e8cbf04bd05be0b78120913b1fd43f8812485cf1a040da40eb81d60b9c3c2489b91d61b963fb88e48d8b1b9436242f185e20c0c63f488f91ca0814444c91118dd221e2da86448ffb02a42c047fb8fee2e0c21947dda1720e523dcd09121551e9e84890a48ecf420c82b87668f4340b4820478b88b2407237bd00320391b8e80190168ce33f6c7f84217842e3f12319cfaf1f8913267d78fca88af132422b45b39e263c9a036c06d1d59169e22a90bb0ffa428a22ac3630ffa429a1b1c4550b4e0d8c842445588aa424a2d3c5a70ece1fec82c45a78b221f74821459188ba1ee4817445d88b21e9c80c445988b21e84802445988a61e2c7f94453843219c47ee4219842e11647e342178432085c37b845d1ef1086610c8fb0842f114c10b85a71e7d114e22f84531e51159e48d86e28943313c59d430b989e2aaa146c30b05190176250805c823316442b3405b8b22016a00cc0190231045e3198116853f0a7c2d94885a04a40e2441cff92021093e799824e90cb3b7c779400b80163b3a417c00b1d99070e88d81c28377446c88f400b8376002c75c44d9a1f6136214ed0d105390e568668394904b432c1ca47fda11e115684083638ff60d8c82a845520c90d8e1b190728ff740fc3eed02b0f7340543d3d0010f433fbc3c5cfd90ce33f0c22cc2191f59115e7bb86f68433117422b84591eea08647c2445988b23e4a22bc4571f41132679e821688bb169c338845d1e7613247a5445d88ba3d622d3cf2508a73c442d34395872a439422990da872b0e5487747678ece1154833476786c641d237bc6f70ece08647c3476788b23e5237bc4571f45085e10b86f709923d3237bc45d1eb51b2622088de8be7261c4c6897d0dee1192132c5f304c910964aa84248d8b054c36486c48da3054c36886c4812f054c04f80968e032e0c380422995ca2ab4235421184d204cc1148210876f053c1db40ef98de04fc077412982aa05dc0a381288323064441747418e9634443a840d582b603520c4c1891759062e0c58c2a8e73298c63940bb8dea319c05d40b98dea319c05c432d82ae0cb20c3c18715dd1cc64f88c70885710ac639436b82be0daa0b0c15d02c1022e0ac808a84bb0974637425f84be31ba12dc25b18dd0c660c1831884c3098463743cd879a31c21eac3d518e10f2e1e58c708e0707b417a82c68d8f121c55f84688c971a24434461f8322187c32546af97162dd233ac1f7038917c611a8cbd047107160a983fb0389162678688a11e1d154e5448a8519010ace50d8a1f05650f464c5868113890a4e3f987f9024909de09d803e84ab10dc5468c7283730f4463841938a2613a2005c1931d4a3a8c0dc8e93001506e60dc8e6304ee0a4c12a454b9e1a0a1c78741c99c6e38e43d387a1025907160518096818731b40e280c3039114863448ac30f6112a60ad812689472b245628c8089332e345be8b72884b2cd459243cfa16a148485b43b78e1e19f433a4259829a1bd44418258866b26444ca846684c7098c637432782a60c9c04d8096864f01d403c823280870134021823285ff152c2a98c7e84cb257c5404229994208da108c269026608e20e5c2bd058e337c472418d8b9a12e42e040ef84d2098201fc233193a08da01ec8271046320201dc8251056320201ccc6d18e222542be87bb0796071406780338186049a018c8a3113a3202001c0030c4d00be4c28afd16dd00b62ef8424805322fc3ba827901d21d1a001c02f005a00e401f803d007600a400180ef0fc21da45c18767006600c40ac814f18da072c37f8783031a0bfc44d87af06ca1fec1c78c6f042231bc36e8c730de612cc2e6888703f217c20e5cc6d005e00b401c803f007a00ec014800301de1f843b48b830ece00cc0188159029e0994636802f005a00e401f803d007600a400187e10ed22e0c3b3803102b2053c570818d0f5e0d941148b9b0d5e072c65f84a284532e0c3b487e1031a1ebc3b3836515c231b42518b830ed21f840c687af0ece1ec43f4849906b20334570838f0fe20494114878a84cb31c41e983cf0b1225841328c6d1161099663782650fa20d9445a885b0ff62bcc092822d0452223c17f835284cb31bc3b382651a3e) (ReplayFast.packedGroup 6 0x2e54c800b173d1e2e56e8a991bf22f743c54b6b96d62d9c4724c5b82aa0ac256fcc171311114e15885b684332a6456e8df9043219c4574845286672b7c14f833298b309f463f4c57922220d444d4c558272275a629cb830fd5282e7ea8a0b1fad313e20585f08b3342a48188598989721fc856423991f222320b7c17502dd08461088238987318cc2d9c5b308ad08e62058127014e08e2617c17702f60ac253dca7b1a8629e2615cc710afa0e041e5446f95862b442374c298816098a613c8dd1e4530960558230984704dc1194c1d95ca1bcc3914c1b8f5a0cbc4f78c6e8303189c510417982f20604158447f88ea11fa02ac1270676015251cc22b1471304e02b81268b33241484a440d98e61b642064149829216622d4cbdd0b52090438e81b70b22411a115cbdd0455115e5ee8456847b2f7411e45fd97ba17f2127cbdd049d08665ee8218842f2f7410b445397ba114a206cc7317d6103255ec71315862af2603cabb08cd172635488b88adb17242b6450f8296143a602c07303c5300e5c283210d1129a656586890e9124ee09b851709d5131e78d84c709a224ea4a9cebb10523af2474c953150e23a240bc1a314d2205a5ffd0bf211a1e9a5ead0b5216e2cdc5ea4bfd9032342c40b48bb92b222ea156c2ad18e52fd61558a810dd61ab251bc2370466240c0558748855b28dc1564bf384da099c63f4bef82fe0e3a5f2cc710b0601c41e546b998da0bcc0be86b88f47263c68386508f3b1e743d1837e97bb3ce44818f3697ab42d450b90b6975f188c1fc892a975b06ac09640c78462031c1194a05940a0f9c6384bab85f20b1c1a981ed11110d1e1a3832c975331c4038849507952a7e093840b014e021604288ff153e03525bbcb771a422db25d0c62b02fa0b1a5cdd00b2182407c8569035124e21fa5cac2f905e6162a372cc4112221c443724b8d945e1ac255fcad915ca11a2540c2ab025a255c5404aada19212e2422c08f10891a6634c8697079528b634c8697076911fe23f8c7e94430b4415e49b792a22ab24c7c6d50f1a1d3a4bccae10ee1211e11b8ca10471211614983b6885b3c341408f0e885731cc2158ca108591e1e55f8a21157904a609881288c2b3f545098fd683bf077c0728786808301040a7851b024a1a3c4db4295852a18522e8c5d11d9109ee422909a84eb09d438e827b1f7916a62d48846851f412c147484390861fdc475888e807328b401c46538c560b440be865287ef0df41fb898e8ffb31cc2ef87fc8e6b25e439a414782f2051a5bfc4b5131d1ace04a86b2942f14ac50b45558aaa31ca0e7c1cf18d91bb63768c6e967720f43e087f109f1196e055865a8cd70cfc335455b97060c822abc55b0aae31fa593c6a318e12c3634289ca9607287437786ac923f05ec48f4afd85a62bbe1648c7e95d72e0c566c68913892b1650d8c0d14f92ab6190812c95571a5c1de4aa98b6e148c4844a35907628d241bc6b3024919de33b81b48d67024404688370d652a8e34589c4953f01d403c823484bb008c00e8c6f081602d412e403b9d7600ec75e4a8f84ba31ba042c085011208d2546c74d1a0e1d3a18cc1e5063129be3fb88f111ca23da534c40f0259214e37a86f310a5299660a858c948f3f545238fd687df12fc63843eb87d60fbc63f4a47940a0fbc63847a18f421d9a0b8cc6d02fa291a0b6c16d02e20482531c689120620424eac68913a91b062d688450d81298686085ac90a703541358c6e8de331bc3788853061125ee2a6897a94af25ac49a812c911b2b0c344874a879f42d485b83cf111918465468610942f14a40938b35142d292e81a90c1209242b4147887e948f15f40f14a3b99c6149251bc6d5025928d66068be0945b31c463680670afa0ed401b87ba944b04c41184a1782b204b250ac13109c928265c18b78940331c425f8fde87fb11f41fe86a2834b27340d2811b025915ae2a4856a8ec7173c3b149fb8ce624aa4fcc7250fea1a5c17347c798e62fac3e344558fda1c9c0db871d048211523b3c7270fda1d9a3eec4d30fb92096269882486c7090439387ed036e1c741b190aa88af1c7422b45d18482174222cc1b70e3a090422c90168433090438e81b70431085e0db82410e3a085a22ec1b70e3a090422e4453836e090438e84531fe101b60db824100d9117e0db824108be3c9a432c00b10c91e2e120871d036e1e2a2d7c4d30b5d0a7e269829e853b134c14e42958fda413c14a49f18e2e1c6c0df4739824e104c19d84e68673049c209833909cd1cd64ad87348aab1ce46978554828f15dc0a381e2839f071c66581ce93db3c341428f0e93c318c462081a686eb0dd41bc812093bb1bac53d421b8c56086a4eac8fb10210bd617a82c087b70f6c1ee8c7e92470f641a483d48cf31a4433c81b490a331b4179814b039916c61f08fc9097b3eac7d9435b9fbe3f841f08fab0c650cce19985b106b612f2376c91110961bb2417cb8312451ffe42488510ffd1f9e5728ad706d1002e120882f13aa3a9c3f787e7001527562e8800a897b44840e143d18d020f4425e89c68aeb05cc2ba854693a7040c08d8a7e80c7018c001851a8f073f047e4406983d201a43c149bf82fa05fc5b7447188fa11c2359c125077a1f4c35949bb824a0a4c3e081a28083010428d4781834206ac3c049b78f82204206cc0d901ae)) (q (ReplayFast.packedGroup 6 0x13ca65ccacb15f132ce63f8bf305ba08d2655c2ab0d3225841cd4ba18aa60e6a2b0c6d705561582367c4070d9e30640aa82b100de01024c6c17d05e608142b5898d1741328e0a681e2948f0a0c13f81268bfb3eac63c84c9148e17f2641c14103a100f601e8812812f07fc04b491987022c42452c5cf0972188c641449f982a2e9c379891114ee25845d48781109220d424f803f12ba1f4445285848f031bcc60a8a77122203dc670849f17e9039e07387811029127e34389190fb21a8424f81d8994329f407b82ab0d461a1c48c84871385029620886a0810b0294042462580e601c43bf450f8bde143a13ec62504f9036e4b08a768193032406d83cc86c309a41b047bd8f9e1ef257cc689170629344e24361826e00fa13ec17d05f6252a0d5cc6f0de624441b0827d050e252c17e897a830f209c01e81ab044e154c0c3473595f21cd264ccf1704790ebe4c58c9687270e4c1d7846681b3244406c4c9592061d2a648cfe3110531267078e23189208fc2d984d1160118d6580863509a216ca647c9b902b6269a646c36f1521321e2e78c8383f216da63ec6f314f926f66388fc107c226f2206cacb081906ee0dd81c28b6b07ec42085b48bfb17f42d9428fa0620a3a4b5c96b039125164a28fcc98ef40cc14747c998121aa43e44c6b92a204b262ccfc118e23ed42648fc91f560f8463c4c1b95ca1192459c8b3141106d67d5853c81b31bcc57080d90369109669884248cc3198467e87c8980f0dd44ce47c987f21f22599cb330315300e84b90a9218616b422881bb03862b74412c825068242f25cdcfab0991128e8109034830f128c0c344c9899231e45c984bf1f8218ca26cd0bd09b12c067718261889616cc58082608ac3344c2b04677951629fa156c0cd015a0ab22fecf0d1e1e152c62c45998b3242f22cac71b010e19da297c093010e165225bc8f10a5d06060fc8180825312dc0fa812884eb17f413a424f849e09d22ffc5fd0bfd2d3e12785fe83772e740dd4883969e220a5b1cb4f201917462e88b62847b3cc411e4a0d83f6306a447c1fb111d25665c8895893f318c460348458a9e300a329c087108916a60f68652896b1b2c2d443f7896a0fda2e4c97f13f1051e0a38c6c8b8707fc04f82308b2f027c2cb445f8b8642da05bc0b713010d165068186865b0d1419644178146105a22bc9110fb1026e058809a84c728f45928c1704b1058e0b381630241098622f8456844b097c131814d0b91071611290b480f3113c03c8260816f02dc0e246b78c2e3f8c35b8b4f1735319e4e58d39138531966378c150fa228f4080858c98c3402465a4c5f98de200c3bf87d301be0492535c1ed14d53176158892087670ecc2f045a78b5a20942d34b978b5a13625c9cfe117252d1620d84230e9d176e2d6903108a224145ce9095168a176a26cc451104a2e7426c81bb172e070a254d0b5216e0dfc2958529095130e60b682bc965714a42764a1796561f2a500cb37142d230e5c988c314012f765b88b8517b9304639682c68baf175c28984e682c30a040b04bff9e5e08f2191c62906452f762598b0a84573c5c1154bb7a00e406a115cfc91e5608ac7d9425b999e096a112cbbf216d084e10982250b7528567f18609169e183c8058617203e28525cfc3b30c5d2d168548b97217a209426c4b2d9faa3f5c30a8a0f19012b7626c8b968ce330e43384a999fbe2e4c80343e79faa0f9c7eb435b86b62e4a525c69302be295a50aca4b0d6d0cce43f90f706652826795822a8137026c2914333a15a43042d683329273242449c49dd8d0a271a4c6c2eb05b106d60ec81250d2e06d24accaf118821fdc40c431986322052381c2d10e0522ee2e78a14842f085c10c8671182117162f385c50b7914f631986708a731a0440840c58576031415e4315862a1c4429c853d06a631b42be82f305a916563d68594816b02d4093478f98162d12341c6830f1e1d0240cc97d14111b961798c6e8a5f213437243978d122e0c1ac4315872e286c29b852f0a7614f429c893d18da2bc43d9857d18e23024110895f164a03e418a481795c222ea3b3cae515b2119218acc7115c22564638895f15c22a0434a8314872f0e5c47881f9120614e43b38c6c872f07e41cb44e588361d021cbcc6d072e15f41394425951627721cbcc6f18da26342be8c710a5e14dc29d853d0a721ecc4af8bb7127a1b3436a8a99072e173c35485b709ca13b42028403027604c4090814f077a1724592842501f204b440b86831696206411381a10a612a6629c87f717dd26363298a6890731824307449183f6213416782bc88eb124423a84688fdb240c40547678afa202c16a45a788a213642d3435b9f8231c47da8fc906b51a4e7868aaf1e1d19de34982430cee0492393c15b0259050e0a1816085d7179c4c642cb85960bac161471d842e19c22e1cb2d166632022d4c8390b29169e5ce8b970bb5164685090a917fd134e2e185e70b79090656e8a991bf216a20dbcadd1bf22a645ee87670e3a06dc12085912081115654c8df915ba2f7422a439595ba2a646fc8bdd09a6090439387ed0e3a06dc2d3839486c72b7454c8df917ba0d8a338cadd0ce1220e56e888288b32b746fc8a9917ba116210bcdf91532085a22ecadd153237e45ee845c80db37e4036445f9bf22a6422f419d9bf20672432ca9910c9) (ReplayFast.packedGroup 6 0x15d63fb89328adf1d043a8874b01562b442c0440f881e03ec32445558c5230fc2db453995262a6c64044598c6a25ac2d942b38fe20aca0dbc4590f4206dc2678ffe8a5b1e9c3ee451b95ba131c3dc88248a2f40cc48244e595b21ac2019c03700650f8e1f18bf289a71a7c29144c7a142425c854859121862e5a24fc103023a2c7a243cc731476109a241ceeb101a3c1c263407580ea020c21341e183c231b20a1c1270816050a231c7cb12e1117e5018b0c88332a843e543f588be42d21ebc6d502790d86145827917290c4600682a30146148a17acad918f90b7675d8ebd18da25bc66042cd87a204b20f2cc7112fa2e440f2427783d2204a0f7c95f15bd0796638895f15c215ba0d5c2d103da0bd20c1c5510ae901f61c0807c827b2b2c344874681fb04dc28b84e6810b0d8404240db8d12204a03ec07d11e206ac25c857d0c461fdc245817d0a8e2e142a7868915960e5c373840905de32e4526893f128622c44198c6a814b0fc43b2407d9a5a02940be81ab03f612e42be86230fee1014201848b0a8e2e1403e88eb106a20f441f8c6f1ab6053c3408121027a204203ec57d097205f431185470a9a2e142b580a5080610143fb8407035607ec2e7807d03de04840a784770aaa03f418884d3193a17b4659407d8b9e15f425c817d0c46151c5c2848b014a100c20287f7080e06ac0fd8c6f122221343ff884b0b262934354818300fa01cc03782e7059a048203ec0db00fa239c4798c6f030612e42e781ab03f621342c986a9109615f40be86230a8e153c3ff8a4d0de62e143fb80a5080e079420c8495090e09dc4b083f5175109de1cd898915c60b742a988f7142614b20f2cc6f04ee31bc25c85cf035607ec425857d02fa188c2a3854f0ffe2e140528403080a101c5728c6f1ab6127c0a781e484ef239c47981830972173c0d581fb109a164c354884b0afa05f431185470a9e1ffc5268b85014a100c20287f7080e09dc57182dd11ee0b3449f812100de146c3638aa284ef1bcc488862514ee118c4b089eb185501f64a5847705da0bf44bd807d04ee14e46ad40db8de615f406d8ae5090618942728a7681b70ed41eb8ae101b5155642b885917a228345268bfa8a5b24fc49743f58b92357216ec68105ce1a64350896114262e820f2c1310241060e0d5884b0ffe0294203872519d5029669681ab014a20d463784b90a5a20fc41e88eb02fa07ec2be86230fee122c2b5854708ca0bac5c2854d091e31fc5268d5b0e4a1a04173881300e607941e340a5830606ac05283f48307173c0be81ab03f612e4052857d0c461fdc2b585470b6e11945c2854d177a21345e9885710b22f44247849318de293436282eb05ba2de4659818317162e3c05580a90aa61552296c83518de186c2f685b487eb173c0fd84b90c4616dc42b885907e90bc615c89a0859b055467542b395f613e20d5cd2d097202942be86230fee122c0be8547056615f425c862302fa151c3fb80a5119606ac4758c571136210c63782f908ee072c16682f1080e21cc269861f12f50bc6311847709721194249898c835716a41788407119607e431182d10afa12e40be854718de33843798c1508ee21e40a6852d056206ac0a785f10da233aa159c54f159623c43448409170a188c25c864b12d21c440bc87590ec224444478845128631bc5b08b59149a270c1e289d3056621ea30fc4930bda187a178c1f90c46173c2be84b902fa151c2a78b85123211942db8ae5143616a417848cb8e4a232c3908ceb0b52338248ac3b5019e0f2a465c5cf0972188c2038a1b05522cfc67048a792c227941e548a585f2328a424c72918ad1f6656c86ce8f0f244442689688f030d9c30446d7827608ca136c8a70259097e63781f30bce09b412f46cf8fb20c7209fc13f024d0fa620583e917e51b164798c308d17258c4a9812c8b8b0bb448a41b198f231641f381b10d2616ca2d0c3590822271a272c9eb0f0d0c665f586d6814b311c052403d951200f2052cc4101490bc63c08c6e85bb0bac4bd40a589720e0431480a51b75068e63788f710f105e638888f106b21392052c3810c522e0c3fb848b014a23c43888acb0d121a0c3d18359025a2d9c190413d82761682052c3810c52122c2be8b83114a1fdc2e7813d080605e42028b6716be2334052857d070205e42a38b830fee07bc0f983110b8a17b41588bfb029e11dc367897b05ba03f2052cc6f06322b945708c1517f60bc40fc80a511ee1a04173867906b232aa052cc6f182a1bcc488887901ee33840a680a503450c661c08629187a2d7c61a85cf09162e0c3fb8c6f12221bcc0fc85930d5229f4544803d06b203dc3408849109632a2178c8db19c207620d1c52d024102960a7806f0a3633ac1da868b0d8a029207ec57d070205e42a3854d0ad6173c24581ef03e60c442e285ed056201bc28d84770d162fcc178897b196609dc07e8318827b0e04314891908ca0c3459f85b715ca1aa463781fb10f2244437980f7027a328453e87210e4a232c49f82ab024a0ba40d148a5880e2292272c8f109c902162058085024d331e56587b18d121ec24b4c8f112d100fe01f8233198702ac5344cc183c2049a65fc96312a62a0265ec067076930c65648c308f0f25843f243f58e522b641fa403d950a0aac343803c87eb0fd43c34cbb90ce0e6a618cc3117ce))))) (q (q (q (ReplayFast.packedGroup 6 0x3ca019ca2f14620a4c01c8a7514e628a46a28a3321920b14019884f15fe037c3158b83109e1a2486484b7020203cc35d8a6305f231b45ec858b05f603ac0738733122500ce3448b83052625848648125149a195403981a5176212dc33c8c7118da0e04315817d0fca00cc864862b07021f8a019c867138e281401989c705f20bcc3db812d0b4205741d087d1120623ec05281fb05fe1612019c1710f760534019815b025a16844108903102a0b0c1af81fb09410bfe14285f0858f1edc39989950259040642782e918da05f408042c5945e00e453a90c9084612dc636817d0c56213c1a982778fa610f2125c7c113a908d65148a33034b43240c1895f18e1060e3158918823f12c43158381030500e6636811f145e00e43d6832505f20bcc3e9848c823f4324315817d06a612da080c43d06a5037e3e6893681b3029c11940cf814e08ba034c4fb09cd00e651490c90c5600e450d8c73146228cc51780cf043604048648a33143631cc067814f00720e242a285330a8219fc06c807301be31b417d814700d218ea080c92b08ce2c441b48ad115ca31b417d817d06a619fc638898b011a43242ca871b1b1631b45768c7111e22e0c4a8899506a21b0a07dc1d704ed01a617d90c90c561e64396809b058e240c16786e7170604ec40984e900d2104a06cc0cf219215143158a31145e31b43cb8d8a819f43240678385070231c45a18b5b1761033e864862b111628bc0468a1b18e628cc51490c90c5624ac21186f31a8a2b940678b5b16822d6460e80fb0cfe1954337811f034a432450d8a33145200e451780cf146204048648b5b16b24324639862b12560234211867f0caa12dc06c8c6d00e61ae4383899503f6078e48181a6834b04b4332891101b1047e3ef811113910366636817d0c560be43ad82bf0fc63252067c0d9019e28bc5188292819f2b9401c80cf00724324080c62b15da31b2067c4b70202286c5198a2918e643243158a2f011a108c33e84b70de6053c17c87710f0a0544636817d043628cc0674101a19218ac079cc6d02fa0d4a06ccc7113262d0a067cb8316fe1cb43f182bd0642240c1cb841a807303cc5178a3103c62bc46368a291436351451990c902fa18ac01c81fb155a2f1c426883b17721c3c149866f1762195463883810afa151c5c28b7917162e3c06787d1163e122c20740cf98da15f41c080730c5605f4510867f0df21c3c3798c7301b20be417682fd05e6033c1c0862b160e1f8c3ba8101108a106a080c7850e9e2b9414585fb093e04b2067cb1f029a1434067846f159e2b9460e8d650f0a069409640d9870218ac636817d058605c4481814d10622c7c3f189510e96361c0964039945e28c41498a29219218ac079808d145e28c40f18c6d143631cc6a28a33007204043e8811f05f6036410d8c7106160ff41b0411f8202053401c80f3145e28c40f1811f2191069654a87ca819f048c63983810c56125c33f80cf0eba106c190847907560bfc215843b0e45033e3c2874f0e962b94055890308da1a64516847b019e00dc63f8a470bb208d208fc99b176201cc0b88c70820300e451490c90c5603cc5178a3103c62bc46368a1b18e635145198bc316362c7c6388b4117162e3c1c08b110de61c944b68911133619fc21e866f11ea22440398571034a118c57285fa807328a4864862b15e231b40be80f3011a28bc51881e3143631cc6a28a3301f60c2c01c8a2f146628a46a28a1b18e628c40f180f301f60c2c864862b011a2c1c080847d0d462fe2080ca2f146628a46a28a1b18e628c40f180f301f60c2c58387d1219231b4046836117f100e65e18b1b18e224f45a08b8b171e0e04588892b0de6108c33f866f0caa01cc21e81a5121e1d6c01c8c1d023e159412588630e9627143a7866b1a1e13e201ccc71070218ac636817d08de127c3a580391206040425082c489f3196c2b3894c894307b42c641a598e20e043158c6d02fa224408081a50fc61aa221ec2f905e60c221b0c67f029a18ac0be808d070215f4211866f0caa01cc60288a506c2001c08e811f139630742374361883604b46b2836108de1d3a185d0c90c562bc4636817d011a2c7c592814d0fa224f45a08b8b171e2e446388381162224ac37984230cfe19bc32a8073180a22945ca81a508de28b41908b4506c21a120d2cae5183a35943c2858f025a1e44431832081f7432410d40f39452286c6398a332192086c5788d45064a1f4c58f90c9145e28c43c78b5b0f5a13e45148cd718e20e045a081e3143628cc3158b1106162bc463690c9145e28c40f1832519ae1e3c5ad8b5516822e2c5c78d450fa62c7c34f8c71070218ac3798a1b064a28bc3d687d309f23514246858d121e15c443186c70ae203ec639843d079203cc0d2811f02b219ac5df84a112911b1e60e888a86171f8c3638c1d0aca1bcc3158c6d02fa03ec5728c1d023e106c4b8830b01e62e541a946c795e20c948648cd718e20e04315888a8d5300e424fc49f000e273201ccc6d112a00e40ad8685825a10444ee430b823e03ec09681a50d0a19ac4e3894909fe0c2c553424b98da03cc15a858d156e092c3f6469f85e64324315817d0f0e0d4a324c68912021d2a250c4a11671078e864898b16b21e3a09fc3c7039a019c09f402b839a00ac0f14625914a331230dcc2918dd16d64b089df0795) (q (ReplayFast.packedGroup 6 0x8fc03647df973e1fbc2434677927a15f45ba43e98dd219da08dc111023627221f1c3e307da102a1f1c3e307d11f7677b8b9e8fb31a2456189c68f9b31bc77c83b11e0232623bcc5a3189a1de4749475390ca1d4a127c62f1c0e17dc406824e8f8f3f945b147bb9fca220a3dbcfe316c518064a08600847b3c6411e465b9e32282221dc43b1ddd002e21d800a8bab1754777462f8baa002a2f0c8090bc1121e404862e8403121c100414982da05222a7c4b10cb511562a784548957083c25541d38042074a188c4b306210bc642782f080131e940044277812209da2e0cacb02021a242e047b38fee2e0c50347538bee1d4a127cbff049d1d4e3a9824e8f63264c34b86528f33311c4244625870217622c3c77f0202156c096441787f6105a27ccacb09f107fe00981fe816302c4093449b98da0be40a6862482df15440b78546860b0c1424d85868b57130c45d446d88da16ac2344795885a16522facb7d0d5d146e583857a8517423484a81dd0b5a114428d81ba84f309e4145858a88ab2e143d8436386c6115485f452d8a5a2b72129c5f504a51e3e151866288af076422b47878de62b6453b478583f2164a3bfc68912a11de63aa8c6c8ecb26f44618c788c6f293446f45c191da1b6459e44c58ba6188c26285c08c6731e45c98ae90c65180e6398a1b0f8d01ee1e4815900f500b663980a300590806292842715a20cfc4e5414984020524090459b97162dec5bc434580fa31b2004c6370c06166c004886306891d8e565855a89e7154427943e587ca0f8a362cc71092a1b123a9c48317fd1d461678c388dcb20b44f744f3897213ca342c7ad0dc9074e00e8023153d058634290268267074c09981608e9f25043038fcd06ce28523a3ceb118f5135626a90b48caf18a432b473b8966242a39acc090e67286c5f045bf883616fa393cb1f1a922c722adc6890ab51c964c38b830e49036e5c180da8e4b2b0c3448397116226da2dac9530b691be6344856e8a032bdc49e850116491b4649e857d0fd51b1e39d8a828d8b31c41a58be48d87244437987d88d7b1bcc56c81068d731a24407417180e605340b846a998e22b8435f456798e20f642c18cbd0acd1a9e1ec834903711a7e5268b6e8d3331c47e089b90c0d1a1629c90288cff1a243d541cd98e20dbc0e6467d8276275a337c7f712d119ae56586bc8ccb22c409645d99706176232dc54f0f6516f660b8c090b7919563f8824a86631a24408432d86620cb230fc409037d17ee60b8c09110d0dee19d8b2a82eb05d41bd87788af3228c47d86d91a3604f217bc2f70af2187a2ecc9870fee311c50344e58de6305427245d198e235541de85968b6b258c39382dc8b431fdc0cd89ef18d9165e5c8841516e5165627781590205163e34e82b68163027405885228b0b0b3c6084571919e236c3bf45679246049a2b2c82d071d113e15d89ef0ac9096e12d844e8acb0be44bc8c6e85cf1fd417344258dd62a2c6068a1b084a2b122b1c14d029612ba2b0c031031515163ce83f48a83250c4e744fb913a204227cc74112a22eb2279c33f161513a662081bf0ae906465cc8ae70321131e030812081b3177c06c44a19276339407e449f92fe1952233c3b1126a31ba231c7110daa2b2c3c6868911e21d4a21ec9031b2110ee2e88ebb0baa21547498ccd1d79044e3ca8112822b1e5408a440d970a158a028c68d00a1014e3468c6300a5061e4118186827f04fc63643fd8ac231ca112c6a704490c460f9876285e3023417841b1836231c210dc8f1043509de04a82768567215c15941ff83fe0c421eac40d18e50f4e60184c6855b034415643b7870a16d21d5cb890d890e8657288a686c3288c39a41f183e2165a114cad10451040e08190268037006c00e82dc86bf009401082dc86a3080436f430b86fa0e0c100837d0e5e05b40a442ff962629da163c93d16e907361ec82c4805707340158c12858b31c41e98c9b07a90b0648084f28487240c47882c0846b18ec5d74033a19231b411a838100663582080cb830d12216a01cc243024a29340ec82e6806700e45c18033219208d45148381143631cc519862b02021a2442d868911e21c445c18a31145e090c6208d451466222c3f18ae510d21eac69e873701be106c42b886711ca0afe3ac8a788437240c5ec403398da00cc637821a84ef0a4c5c1824a846b31b40198c6f034a086e17990c902fa18ac1a941a598e225620c1c8291025033e13580ce820740a4462891a820318ac4954039943631cc51490c91466086a019c033059e00e206fc125149a108c33f832108361d2a01cd0c9006600e43158173092100e6019803914ea29cc5148d45146628bc06f8c6d219205cc315897281bf43240b9862b01be0be448882be81bf432418480f712be037c4ab87d308360402079c06705c9037e0c18c708067286c6398a291466432410d8689170628bc5188293007229d45398961143631cc5148a330066037c17c80f3155a2f1c5e687ad109e262c05380eb16f224f44c58689052643242118bb1076e19e46388c6d00e60e040c187e5129e1e14163899f0206106a079c03914ea037c0798c6d04ed03ce5178a3101be0be43448b83007229d45398a4d01d603cc08082350071040e0ae80a48203108c3c240f385f2106c63682f30e0d03ae25d81031391037e864862b096e) (ReplayFast.packedGroup 6 0xfe447686cb0d36337464589a88143237446c8a06813b07ec4208a9680db1c440c7884118e60fe441e8a4d0b9a42340e781db1ca61d540fd8c7310820fe45a48a97098629c487b883518de40f480990a1000223b4638823f09e233747148e231c5e31ec03680af019a0dfc0ae81fb18e6210453883f9152e20d463784c118e213c47e0875515ee43242e690f7207a404c7ff90a111da2e0c3fb86890aea1f0c63a8c35184e206c754893d103a05840ba816302ce35f47d580a11c4637fc7588c7b01f20fbc059809d155101b67198fab1b9e383c2e5862f1c0e17dc70685ff15ee432463985cd07f23ffc2ba8c35184e3aa45ff806d1bc605bc1b3887d09aa1e7437c41db831e217c373418f91da000463981cf031e076c638897d17220fe42e684b91c063104388883118a1076e3888b6b07021c446c78e5119ba0c6c3368586831f073c63980010412076c5c8897d041a063c0ed897d172231cc0e782091b2908366378c150d3a19745a3820398e617341fc897d0002230435280010775076e638818f19c231c40c78001039e1c4463983f918de305432e869d11da3374645866d025a076a0c7cc73039e082400088ed00e60fe40c78c73039e08242e683f9000201cc5268203149a31cc2e683f9039e0824000875e84130004476827702022e0c3fb8a4d01c2281c62082090b9a0fe43fb8b83167e3604638820d06de1c4466e835c841b0fe4388892b1ca20d72104cc6f182a1a7409685d103b729341fc8e511916156a0e7cc73039e210441a8c6f1c5a17620e7cac30e3e000458240e581ca27720bac07303b60f1a0b7cef910e631ba0b4c711182a20d40008431080e36cc41b8e08828f1ab4132825881f338341278bff0e9d03a662687cc8003234431388d3000203a463980f90aa22b2c17c8073097205a42bb81471bca10140b784b90c0638620b7c20f149216dc27b820c82d322240748c730002082456580f9068a12e44be86d911da01cc3268169080a100c2038cb70c7605bc0e7831502ea20cc19f841d08be0ff2106ca6d0bc6107a0b4cc73041212e42a8816900e6349c20f83150936151c1c4838b0c7617ec0a98aab117103e648880f9068a03a44be800105f201cc637814b1bca24f44578c731596180c6208bdc81f30d144be8b91122203e457b88d716d903e60748c7315960d145c8864d01f2260c4af897d0db200044768c6f04121a5c20382b1029e073c1c187771c7e2ecc1f48af514860ada0e7c0730c8e1d6c3a640f98e361c5c46a8c9681d303e40748bf7111103e61a280f915ee2e4446b84da81f3092c074c00101d201cc1a28c0901f212c457b8537093622e207cc07301d200041a281690aa20be440780f915da0e241c5858481f315444be82f91812257c5c88af104422c942e6814d093603e41bd81cf0a7619043f3815b0a7e193a074c34512fa31046ce4017867e0cf468440018fee23b40008b8301c1000600080e9020209dc00b40e9800231cc344830c802f1c6c6398acb10660aa449f83fc80030fe4074834505f223b4039897d0fee2e0c070831914a229c41c68c6f182e10ac000871b0e2e23545c883bd16f10006373801711da0a5c0be84ab041a000411a831b0b0d10ae47687f7170603843738017020225f41fc86890e3e201456184ef0e4a14843da82b708fa0cfc375842b079229ea074c34501d20d145c187f71b02092c18cc9590689092e0fc8a9681d331cc56586d901d2101c4d985c081d32e0c3fb8d81020223b40708c7315960c6415586e7027625f434480e918e61764344824b11aa0c363ad86dc84972b2c5c187f712fa1a2438089db0726273c19f8b0881d3092c35084490f6a1b744ec80e914f2305c186431998e6286c18c47d98fee2e0c6208b7089df1b9c5c180170fb10d1646b834486bb322c2c3434591a6189c388880909de31c44768345111e0d74639480991da13bc6388d1d0eb6223c34486dd18e60fe454b8af710121764645892b0c9513be3138c71130631cc3ad83f307f21a8c645847d0c9505860b084ee90f725142d846978b9e2cfa20acb910829168e11f85a283431a5c60c40e1834203844094175906605d462d4873989a21ca0b0c81f02c1000629d800090f30e04404414795da051c31d47a58caa049236ecacb1ba5092e36e824b10651e763ce837f0f4a0fd22d8ccf90b6233ba439cf0110d30ec451c48658bd6179463f47658eca2e6a306cfb51f820d6c7e490070f8e40843068295099e40d202ac93b00a90c6618c8c728df323c437c485b912e3b8c24147638ec6199242cc6270fe910a62148ad115991fae3f58c7290af07742d3483198e231b40478095064a20c4637895b10b920c631189591061212684a85910b4d20c60be838e905317141a940ed81da31c230dc5830185026e0fb809a868f04843398346816b31bc05a861a904b162c24d858c87df26e41f747bb992238543dd482184d2308a40ac33b13ed0f360dc8ced0799203e1c0857d129d2036130853c8d8b1b3418f4185830a018a0e0c58b114a34a200bc13b0b9a070200acc71002e005439786c4882b10545bb4809870a15d2346c68d063d1ff60cd850c8feb0bec15d47f1845631e2076cad701d91a1e60b85ef1649060e34381828fdb0ecc51c865b0fbb0ec43ee40c398da01c417d80c28fd711f43fe47e59c46))) (q (q (ReplayFast.packedGroup 6 0x2032208cc910f760f8425e423d99321f7411e437ba142423480984cf0c160dea1ffcacb0d122e0c4be8ca5056e150409640d984d603621fec78b04f50f9e5c18cc687cb08fc10c43e390ca13121e9c1c9090d0dee371860f120e1e8431690950b22215a1bccc7312fa177c1bc8c471c950de6639833d133a11e41fc837906f60f4663983fb00590f1e4ff8794877718b41e94253892618841294395852620621c6ca31145e2934417438b835e140a178c92718962214483860f212a18b485490c305e10d8e56d87130f8909ee62590c10b5a2214483860f212a09ec85484d880170d8c005438990da2e52199c33304990e1e86485ac86fb289c272437b8b9a32ba1aec17d02fe281a171c60905c50d1e2e684c10aa9092e14e824a868b25ec40743158f5e1632125c24b06290c461af83ee861b0e3c2b2817b07fe329a182c9610f0d0b8e30780b30c2e1bec1714167851e059a0d2c42f086a31fa020cda7034a34b402042d9a00e0b3618890b5216e14ac305860f20360a5c4938c4b0c5a0c4412790b703762cdc5d185950599072e3208c83024d069602081a5097217620d2c305034a0c34020817d18e618943948841188a23ac3fb87990c4e0fe44218c6f08e2072c2b582eb05ee123c16c41a5861a0692199c7ef0e8d0c6e846901b052e249c7108c4b212a18b4483824f205233c454e831997462f5453042f1849e0bc218acba319e10c46305901b0c1e0a5c1884223832a1fbc11143118c2e249c19942659b123ecc3058fc90c1e185c1278cf1174616b48608c4b124e1bec132902920362a746d6430d98e601041828e2d0f3231ba182c5d9008105a630486fb0c1e05a2178c2f119e10c0e0a581c685c7093c49382e319e10bc62d68ba285c71b045d142cd920e16b484a81dc84831174819824085531e9c85f427b84f6187214fc27b215d0a5e810903684cb407c81b425b8c5e17e212cc62f0bed093e87b85ae849743dc14f4235815611820e1cad10c622ac4235400b872a10ec42a8eb1093a2d5c7758ad317fe295467c901f206a249c43f90ad1e0228e47d98fc918f2401c80d9031120a425485490c3053a2b7400585f70bfe18041b386090c1e18b422881c3173a44820e1c1c30c621772101c7f90405088600989fa841306542d142058606371a0f9c3e507c507be30d8c6c83cb18e42ce8a0f113e00c42084185870e06120bac25b18dd03a66ea85e08123024417840b390f605d204ac095011a1a1204ec375068d0106313804081332b840f74041844219641258b83013a19340f287f711d608845dd8099080a100c0598155056201bc416804081672e0c32688eb177638fc0a7868112121914090824e81333a4c42a862f049602741048b830c9a079403e90c90fee23ac8098235130643dc27882211776133c81e908d08ca125471181951c0e17dc13281f3011a1f0457a841d0d662cec4dd8811007a269c7068ea9025a1a3c67f815f12ae250c04c89a5136a146c5b940999f5617a42ff8fc10c0e1a5c66e8ffd06ce1824102891f0c1e242404c82dd016603a452a41f397061fdc4758e3f0d020d645dd8a4d152207ca125c2210cb2079467683830496130c158809d00fa0e143d9865717060dbc12c826588c6027212cc655170619343fb88eb1c7e076434083590405092e110865903ca0274110837d070619145c1864d11d62eec12582b102aa38fc340824f89f604ec0bb8642849702740f2898304420df41c1864519b507ce32687f71c7e07641018c8a83cb02741108c7115c238143fb898303ca2e0c71f869503e6173c6c0841d0556379c1328592846b02744c188af044108265c188eb186a0822110c09d10d5067e4be812d056e22f204ecdf3013a31cc638897d1722067c5c887f712b238b4380409d8c6231cc66e8b831882348c3188c7307f211f4638897d1b0233ec04e846b15ca1afc46b82208447169463d422198de3054171858e841f17b4182420d8a8a1e7c3ce420b8e3e1fdc392420995922432101cb830cf20b320b7c96312a605ba0edc7b71c2a1f1a0e7cef718de0d6c11f863483431fdc5c08c35140d05d67df8c71128a05d20cbc4cd09d1063e39784c6815f009401183ee815b02b405789a6803f007400f83ee82eb12fc67c416f93560b720b4c92702cf43dc610416398f218cc50583e70b6a18d20b0c2b1062101b6388862702c231bc036827300da2b2c71d800102c231bc41a82e3182a1a740968943132e385c278864d19c234b4379816910c105860b1862b00da0584102864d02ce068431f827682cf01b445141638c4e065c0368161172225f413b8b830fee2dcc57981a082c3189c638816100da01f20b0cc7102c21964476806d040a2b2c71d8d0509be38fc328875d0eae107409682ab12ae29fc4c48a1f169105860368acb1c76228c2ec8b8304ee04040368acb0db233742318e3f0b82199c0a883d1143e3232071c073029a1432061c3b310d102c606180b0816742844d38bd50d6d01b631380b300da20fc639800102c231bc44080e313c6000438440e382c231bc60a800100da20fc17180b30d3a0adc4af8b9112fa2ecc036816118de220463988ed0e2e20fc10580b312fa0fe4365820319ba322c071858682c302cc639816100da088a0b0c5cd07f22e444be8205124203e65c18c74816731c40368c73107e) (ReplayFast.packedGroup 6 0xd9c304860f0c5a3f047758f0114723ecc7e48c7102c6401c80d8907212a42a40ee85a7217a0aa41bf87a1015a254c22e400f988237846368689001e2b2c10290c916ce2da4103821b063e1b54188420598da31c40078a1b1596133c7e08fab18823c8c70785cb1dc61754749824d09062ffc52a81d3169e378c7758689187e40f46049013040e07b417982050b4227bc121839701b605ec18f86d502de324c1888bed19220e141138ea918ce127452d83b301863ff47d9843505623f245888c791c46401c80d81c8840f003c6368c4101c2240c3a1420585e605dc1a941f5863e2fb4366899481c319346378bd705261bcc5658b83185a30dc1cb80df097a00f442787d300772b143b5848c801f31b4620800f219200ec05bc1ed0dbd00ee6368c71001e43246208ddd006631cc0fc8c6f0de62da40be8c3f07022e0c604836913c2386c572890306562e34083839701c20c74096870f0f5a1c52009cb6902fa2d545b38c3f070215f46208bcb07f207e470984b9092e15242a6801317b20bdc1758aee80270fe45c1868915e231bc3798c650fc611943f0876915ca22c43df400f801e31cc2ef8c6d18e22e0c0fc801300763be405b872f014619d44f085a1048e1b5c53140b780763be43798c6d00260bcc0fc8c7318e230fc1fc8bc90bbe2e0c3448c2d186e125c4f0812f08ca168412182d315ca124c531831f072e036c1d286ad0f7e04ec055896102b2209c4118233081614e40f98bf3067614741b5403b98da004c17983b103f231cc6388c3f07f2003c70785cb1dc6074c7d58c411e462d3c2ea8e93049a120c5ff8de31ffe0d9c2ef8fc114aa3bac81e9013047e42848468f01086a28e43058fb30c1e3f240fa8ced0e5e081405b80a31c4627842d0846b0c26090c4108487059211cc2fe83970b2a0f3c80386fb0c2e3aa480d8927007507d68468c6d18e230fc81e8e0f0b963b8c0e98fab18823c8c5a785d51d2609342418bff1bc63ffc1b390131f8229547758f01086a182c307801305e607e463983f90bbe1a2411f90a108c2125c71184870362401c80d8297124e312c31689e1025e11942d0824305a60b24249831f072e0f3c05590c11042169c2ca85988077312c10c401383f231cc6368c71187e0fe45e58bc90bbe3ffc7e08fab18823c8c70785cb1dc61754749824d09062ffc52a8eeb17061a2481e8c2d186e302411f8c6f1dee1bcc7808ea9086a004c1c289e1025e240c2ad89c5138e0c7c23882070076388c42c817f072e22c409687bf0efa09e201dcfc11f563a4c1268eeb1e0228e47d98fc9211a172c0e98b4f0baa120c5ff8de306ce404c305860f214231c40b1900720360a5c4938c4b0c5a086481484ff056a2a6c01d8bd5192606dc86082411091004e63881f918e630fc1fc8bc91ffe118424b8e23211a31b46388c3f207a383c2e58ee303a63eac6208f23169e1754749824d09062ffc6f1836720263f0452a8eeb1dee3c0421a860b0c1e428411f84870362401c80d8297124e312c3168c6f1d521bcc3448c0913c204bc232890305a60b245728493063e1ab408383cf056a1a2c22c90c107ca169c37190bd0a2e251a007cc6d03ea05dc098800f00262f2c48484011af60534637848d1c3506c67e0865b12ce06c226cc3d704850c465c183970ec508e629e8311085d0836106823907e9081e7868f0f0b12295c4558206835b27b42338bd480cb059416781390abe06b403244cd82f60d4a263c7f711e21b9c565868917060bbc20484c5949a281a105c8f104160da225fca3905c512f606d8acb17061a243bf84f90ec621bc5a88b5d149a0f1451e43d38dce036c403862907f235cc0e188b10b0d07fe15181ff196107160ca8eeb1c1e3c0451c865b13fe0f4a081d08d038a040c0b444ab8c621e5a254cb8315e2216431382d880cb0b3c09c85cf03f22424621803500c9126e6208c3f03f20dbc3fa830b985e2c4216cc17b02ee26fc15885f284230dfc34188f912020fd20e9c5d504b10696850908d01660b620a4cbd506fe00d44818d3c80c70b3c09c81ed0bbe0fdc0b689e703a6211c185814904ce07cc031821108260d2419d84e306d615640d2416d8bbe0fdc4f3816c88773eac7d9843a87d72be42208446863711e41e840c789ce031c19f83eb13850b0e344864b192a0b0a178d01b0636128c1784471867e02ac52d842688c312541b4445f8d122b2c38888f1020205e434182ab19750b8e5ea82e2887710ec5cd44499206309221dc23f04c10726850908d110a404c37d8295124e312c3168ffd18e6383c483837b212a42a40ee85a7217a42d485b8b37166a14ac0e4842b991e20321f2ce0f07c906d679180b3086a1fb4780842b1ded007e850908d217a0aa425487a1003e0f7c0da86e28637428481388c5099e24c418d43db85a60f6a0b3d01b02cd0f96771853d015e007c34983e4881f103c2b0443599f216c4057801f0d2628e2218c5df06d2279c1fb83830e5a1d421ddd08d0c161b8c30785170c5a42541dd81dd21521e842d390272052231485e8a9d17a910be7078e2307c910ae707849d083e29ac7494219a11a241c84a81dd2152169c85e82a9038a1e8400d82190dc5107e70787e4863342346398ffd0166401c305901b0c1e0a5c49388ef1896241c3169027205223141278aa5063233c220ec2dd1926)) (q (ReplayFast.packedGroup 6 0x3ffc639800f1f5608fc8508fc118e231b48468e0f0b963b8c0e985d51e462d3c1f9903d016a0ec46568e9309520934711848301d22ffc51c8de31f6602cc1b38fc900f643247548089200e406c14b892718960eec057827b216a42dc59a8b370a5214ac2da842a816b31b46cd908d18da31c400783f3207a3ffc70785cb1dc6074c7d58f23169e17546378ea90666120c5ff8de306ce404c7e08ef71dd63c0452a84350c16183c63983f9047e428474984a914be388c3ef801b0362402437b86e3052e145c63b90951896077431683bb219205f425c8381101e15ac24b854d009a164414e8451037614b485a90b70a4e20a2057cfab1f8231c48139029118a10dc54e841c811331e43b280af141616d4580407b87f205f425c838117b20bdc2b582eb092e2bf2026cfab1f8231c477187a1204e40a44628437153a0b7464983c7036d010e63784b680373eac7e08c710086006c1af896312a6292c64786708087388c7e08c4907c900ce80382f0802711ec2b6400f8026395c009800f18e231cc16781f90e7e02ac3148999119a0fe409789a8804726143354013802631b4314864d00461a2438888cd11c204046b484bc8047008c8648b6702fa00843b4402398da003c31481f90026404c7d58e0f0b963b8c0e985d51d26093424185ff21423f047918bff1bc62954011862903f2193456586890f92069c481831f00421b3436a8a4114b62d944ca8c6701b6089c5f640239ffa0d9c0f1864d099e2b2c34486290b9e423418f802101561b3436a8ab916ca262c5268995134e40f435d88b705d233e409d816904662f54044804d04d60a144298a6518dd00865658689063e1b3436a82930621004e00781f918e6004c53890c88027404c7ff8c7318da31c4007862917063eac70785cb1dc6074c2ea8e93049a120c2ff8eeb0d1207e42e790a11f82004c1798bf71bb22a5c1fc85a1025e090c26084c301b21aec18f813b015608cc4108249048a1a641f787cd0cea07fc1b38a550dca20b4397806119f2176481e8102802731cc3448c6d18e2003c31481f918de30543798a9707f204bc57b802117061a2438888cd02021eac32580131a7a106c572873710ce29e2010c1a70042240c81e831f15662ad455d837d111a1c940838b530526106c1168c648043003c63983f90c5231c40fc812f152e3b8c7078e93049a3bac77b8f0120263ffc6368b831f56172c0e985d5090617fc34485cf21423f048468f23034e2ffc48182c91bc6295418f8367086a02ac0108c73216a42dc26a85270a5214ac26b87e9084e1604119804301ba01ec5ea843f117e11141468288804305a48139029118a099421b82dd0fda3842009c711119a23841e9400f8c623eac11f8fc118e231b470785cb1dc6074c2ea8c3f188240f47918b4f001e27b400981390eaa0b3c6568ddf1dee388c6eb8ea904462ffc20f8eeb1bc629541d987ed0fbe10447d981b103b6081c10290c90702122c5564013801e056c63680331596193400981ed01c23ff401090c916ce2da410d8310804331b400982f303da00cc50d8acb1f823eac6388c411e46383c2e58ee30baa3a4c126848317fe29540e98b4f1bc63bac5c1800f13da23140ad80230042007461f903d185a30dc604823f06ce02d4636801305e607b463880330c9a286c7e08fab18823c8c70785cb1dc61754749824d09062ffc52a8eeb1706003c4628023187e40f46168c3718121bcc5eb8db3052616d475480d9093a06d406181c91c46090c1cb84bd007a1dbc53e41c99c1e172c0e98fab169e1754126848317fe378c1b390131f8231c40e4843b176d02d677c8f01086a007c2438e2300e212ac24a80b502fe090c0de8311072e0edc01e839a840b23144f6801f1ffa0812103c2cf027231cc102c0a713ae07e2070cacb17061a240118021003a177c54f80d912061b14149401fa11a404c304860f21421bec4938c4b0c5a3f0463881b10b66401c80d890706f6425429e90a903ba3f54056801f0b4d03660118021003a177c06c8a9f0276298a009cc6d18e200cc3268a1b1f823eac6208f231c1e3b8c749824d1dd62e0c344800f13da23140ad8023187e40f46168c371812404c11f90a1211a31bc77b80e117ae36cc7808ea911f20a4c2da849d173e06c410290c91bba2d9c711842f0d42402480d8907212a08640058ffd002508168468c6d18e230fc81e9013001e231470785cb1dc6074c7d58c411e462d3c2ea8e93049a120c5ff8de31f8229544f68eeb1dee3c0451c84110c12183c8508fb318de3aa424e80230066286c6d985b5173e06c40ed86fb124e312c31680e102b608fc1028ffd040e388c21790092036241c84a90a903ba169c85e82a906fe02b40db4205a11a42848098fc11f56383c2e58ee30baa3a4c126848317fe29547758f0114723ecc0ed86fb124e312c11f8c6d040a388c17d824303f108667ea8615134e2cb4507855317c6103a019cb83001e008c010801d18e6177c01981ed01b22a7c09d8a630b4100ce6368c71001e31cc1038e23211a30fc81e9013118a383c2e58ee31f56310479185d51d2609342418bff1ffe3f0452a8eeb13da056c11f90a118de3bdc7808ea9086a1bec4938c4b040a43240198012840f30fc62084ab08c205dc0bd872f0ce6026a102d08d0b96074c5a785d51d2609342418bff1bc6) (ReplayFast.packedGroup 6 0x2ac09d8bed007a08cc271818704de2cca01dcc6f0de61c3c386864d1706356c14989950fa600f401d40c3899e388c7078ee3047e3a4c0748f230b961754636822309062ffc638800b07c23f043a9860706e243240fc903d21424234565864d20261e8c09f83b105e628e44a28c910c12183c070864d17ae0a4c6d981f9018604ec35d824281871a2456581f90b9e030c20d83970485038677c84870b660d6c7da81db0df6249c625862d1d5203cc0708ffd200e406c1bd8103042d04fe80984cf1d2640f47118c7107c23f048468c6f1dee36cc75481c5128a324441c803e825718a461f8d7c820f31cc4ce410392c6254c5f640f381d228e424385b306b640f463883e11f8242340b78bd50e3a430463085da81bb100c202856480f707e416789e0807f36cc37990131596133c81e8e23211a3a4c3d1868b18920d6c7da81db0df6249c625862d007e404c565823f1f8231c4707901b18c2401c10b8ffd14ae327c3348ae514a61ab201fc907212a42a40ee85a7217a08441bf8ad500132a14004400b8c4e002c0fc401f81561cfa007c713216a42dc1068b35166e106c324400b803e00fc0058acb059e1cfc055867e801731b4007801f18e2002c01f8d8f18e62a5c57b85751316261438889e9059e0594637830714dd00fe00f871118da31c400785cf0dce1a244788b830fee04ec06e864d00fa00846b48a6902f200fc263898b1ab60ebc055815f0cde338449e823105f209ac205829b00f50376638800f0016007c3fb8b8318e629c43e48a07130a262c1c283f9170623c434486e702021c44105812f15ca192c3d58d3d083622dc39b8957057e19ba03dc0fb027d007e6368c89003e383c2e58ee303a63eac7918b4f001e31b400585cf047e3f042ea8e93170609342418bff1bc6295403d8fc11f563c8c70785cb1dc61754749824d09062ffc52a81d3169e378c636800b001e31c400f90130f1240f4267823f214242345388ddd1ffa388c52f83670dbe03a43048c6f1dee10d430787df0df606c449390071896406c3168907212a42a40ee824b0552006e3d086e31d52006a03dd0c900f603a4711879701ba05dc0bd8c5c80f7193480986890f1240f42678acb1e463eac0818d1b0e1a0a4c0d38903063e0f5c4ca80db00f63ff43e48a4114b603cc5f64103a0261e2481e864d099e2b2c79187a300f602247fe40f3844e319a044c7c915961e8c34481a712060c7c34186cd1482022203dc36700f5037616c879680f742847e08c71211a10d41668169200e2f541bf89ed015a1fc200fce0f0b963b8c0e98fab1e462d3c0078c6d18e2002c2e7823f1f8217546398fff133229c454b8dd91d26432457b84c11706093405784831c462ffc0748de314aa10d41b38043003e401c0d884871dee159433a82571df1010e56c89870086289c55e404395b2261c55e8a2b105d007e850908d207a404c166400b8086002c6368c711812286c4388b830fee117a005cc6d1b3601ec7fe8c6d18e2003c1f9903d0086193470785cb1dc6074c7d58f23169e286c2678c09047e3f042ea8e9309520934711848301d22ffc6f18a5506ce10d400583b105e61b7c86480dd001e2e0c75490c918e23f047078ee3047e03a47d585cb0baa09342418bff14aa10d40e98b4f1bc60d9c5788bd7052620bc35784db13162e3c3d6873317ce2f8c3e58243003e36cc1eb868b0895037677c8487003d002e8468c6d18e2003c1f9903d00f63ff470785cb1dc6074c7d58f23169e1754749824d09062ffc6f183670086133c7e0823f0952388c0748a55086a22143078a1b214231bc77b84871d5206c400d90070dee128c14789071896425431681dd202636cc37187a10b220a7422881bb0a5a42d485b8b370a5214ac64785b5035a002a061c74108922a32044c99517d901ee6368d9b18da31c400783f3207a010c3268f23099e30247d5823f21423f0470785cb1dc6175474984a9049a388c52f848301d22ffc52a80c307620384179807b147243247d98ea91f9202240ed80f317062bc45eb8293105e1abc26d898b171e1eb43998be717c6297406e40f39df21f7c2d98239201203cc3c684d881e7128c4938c710b96074c5a785d5049a120c5ff8de31f8229540748a39082242345ea816f19260ff2061c00f1706010c3268af1181231bc3798bd7052603cc63786f318da2e0c34480430c9a30240be80c30e1e108c3d687691c360f1425740c3a11a42846368c71001e0fcc81e8043099e3f047d58f231c1e172c77185d51d2609342418bff14aa08fc2548e2301d2297c77b87df0cb63ecc0d881db18de3aa400d90090946249c62590132036241c84a81dd21520fe4344817d031a2e0c578864d17ae0a4c33b83810972253c2b584970a9a030c85a812b1051030e85e829d03a62d3c6f18411110a183c3168451037614b450d8db31596263c34580c3036e269c1cb876881e720bc35784db131629345c787ad13420ba439984af17ce2f8c52e82f901bb1f2c09e8242818727fc2a5841b0b8a0b0a05ac8f10e2234f42c340af8f2e12546b989be808731b4057804313d20fcc5788c71001e31cc05780430e220fe42ef8c6d02021b9c34488f1170621e436887f705e604ec24b80db01b204bc35184650c961eac51b847b0926106c055826917e6057c118812703d60a6c07940afa026)))) (q (q (q (ReplayFast.packedGroup 6 0x54416803a814b177c00480fd0012177c02a8c6d18e201c424a82fb002a04a42c1833f019213840938141014a0e141c1872f15d619cc39680a3025e08cc027805705320742052c0090bbe01542708c6d18e201c424a858301920bec0218b830d12104c00a81290dfe118408586210c3210342b4805d00a2247c33981210e5a360c051823315a2291c063402b8966189c015409b87f6026a044cc7318e2049c1a48915079a0e141c1872f014a001433980a3040101165c1868907e6125417d8631095626046b9817f03ee0fec05184170cea134c4f0824303861bd4531831f11620d642ad8737083604b43a588bf0e1e1db43b787a9064a29f2021c1290bbe31c42c1816d13ce072c3978914807731c424a80710b0624540f78126805704a417d84cd0f1d007e7718e93049a3bac074819d0185002e69e86691206007a004c00b00122b2c636868903f20b3c0b2873f01561eac007c6271bf9002e636800b001231cc2af833d0b56173c6f78c7113ce0112004c6270076003c3888c6d18e21fdc00488f1111e01f42e784f10e2223c434187f70d122e0c56584c70c9604040158a6902f219bc3ac82ab0582255c3b08a3f14fd00ee638800b008635f2007cc710016010c1b7903d007631b470785cb1dc61754749824d090600241f0823f21423f048468f23001e0dc4634875317fe388c8648c731ffa404c30380e9099e0d9c04484871dee0ec451c81a501660d6c0b490b5216e2cd429485b51d520982044d0a11f82423432d81a501660d6c0b481ad0b65010e004878918e2002c636800918e607e41b885cf07f22484021403f82f6018201dcc71001600ec1f9836f11e21c44604803f020d00ee6368c7100162e0c34485cf03f20dbc01d82f301ba0fcc604808914362b2c3268243063e02ac36686d508ca0a4c4ca81a70d460e4c572848f0926298c54082d3075204ec0ac823309c62fcc28e840a811331c400583f31af900fe50d8acb0f461934344868303e900ee638800b18da2bc4004837106de07e463783f30de600ec68d870d0e1e069c4ce890318e60f5c50d864d1ab636cc14987ad132a1f4c26d80db0e6a0c240968b8f17ce2f8c3b58186807731c40058c6d00122bc463783f3202640f41f08fc11c1e172c77185d51d26093479187530c0e120c5ff823f06e207e42548e2301d23bdc243865b128a324475490c92142423401d8a1b17ae133c32682930c12136c3078b8f007d00ee63786f318162bc45c186890b9e31cc23c83f9193e38c457280ab171a00ec149882f09b61abc4d1898b149a2e3c546831f0f5a02443e98903120204ec2c6823711561f2a01dca310a5d002607081f900121c44466803b059e1cfc661403b81c218a400481f9119a348c61e8c350b9e00ae38886831596118c3448b8302021b9c3258a6901b605e401e813b0f261e44055815f12ae250c1e18a37046215ec148829b0a161f2c6008bed0e4e2d3451f814d0a02062c142802a801331b43148c891d26383c771823f18da31c4314800900160dbc0078e2301d2038401d84cf20260f847e085cb0baa3c8c12687530c0e07e46348ffd06ce40f42418bff06e243242e790a1211a2b2c32686891706022468d870d0e1e108c14981a71206298c18f83d7078a04ec45b80ab0466032c1d8826b097d032e77180e90b961754126848317fe42346378ef7182a1bcc243858d0cb60a14171408981c22b2c7498e0f1dc608fc6368c710c520024005836f001e388c074803b099e404c1f08fc10b961754791824d0ea6181c6348ffd06ce40f42418bff06e24324850908d0f46022477b83b114720c64059835b02d20dfc4a9813e81133a4c7078ee3047e31b463886290012002c1b7800f1c4603a47918089090e196a044c0e115961e8c638800b0c5200ec00484cf20260f847e08e0f0b963b8c2ea8f231d2609343a9860703f231a47fe8367207a120c5ff8c6d06e243242e790a1211a02cc0b4837f01e61a0c2db8903080a100c4168322801f0c2c3cb400981c2133c8098ab515661c4c56087a318da31c40058629187630cc1f08fc11c1e172c77185d51e463a4c12687530c0e120c5ff8371219207e401d823f21424234004864d011100267fe8367001e0ec4004871315821e8c0fc8797025605dc0bd80d301960ac409e40099c46040c106800906fd040e081871315821e8c749823f1dc6383c2d984871df2305465f813f9d522c02081c0e914722514059835b0c1a1bec09f400fa026133c638800b07c23f0470785cb1dc617547918e93049a1d4c30383670c121c4c56087a309062ffc77590a118da42346378ef7182a2e9417a86bd1e0232fc4b08a85001e040c05986fb052a185c1278cf1174616b48608c4b051e406c803835b02563aa4624413fa00e059a09ecb4917d904ae34482fb0f2e090c0bf83970b7d040e7718e0f049a3bac6388a390fda27b42168a5f092a0732061ca3913da030a079d0b509ae0522070cc6d18e2002c01d8c730c5207e4634833d06de11e41fc83d1156238c41a38cb1105a02ac48f87690d1900ce846860b0c1e428401940c39dc61fb451c807b88ce05ba01dcc6d18e2002c31485cf176a2f045e48bcb093630fc61b8c2d18820dbc0fc812b00f6030c68d89e1133a240c01d80dd0b4211944fc8c8b15ca0ab45c1813d0726298c1cb80db0752) (ReplayFast.packedGroup 6 0xbb4637801b15ca123c67680610ee219cc090872d12ea04bc0a9867513c202ec48180c1017a016c08b8053022a00941f880370c6e038c427848c804b31c403383cd0116258407d8447145e0a4a00dc00518da31c42558009025231cc1fb863106a60bcc17682fd07e6006c5c1868900ce00742c18d7308620da41c1872f0ce61cb433a81c30d46278405d89c708f611cc48180c1017a0fc402d8119022e0f340298115011607a40f386b915fa1034283813b0325006e3188b8302520fdc2588381101e047c29a818516d22d9c1b4856b0a9a0d4c339872d091e171409789e115d6298c19f80198276175a002cc73001231b4002833d096611e46c283d1014e31c41b7833d0bbe160c2508339024e0054098806f0139005663886a7024d00160048c73077e001463985df18da31c4004858302520fdc00a80a7003604e416789e718aa033c00c401b896e2e0c3fb802f18dd00560048c7318e20fdc0028c6d0252177c2c18413002a05b44f381210d1201bc00d82f313d2094c30c8062803731c42c18c6f109a1bcc60689111ade07042b18133024e02240af841b1b5d005620981290e22177c08086e7096e1a245c188f10fee04ec637881305e60054093815f0676106c2b789910ce5005601281e1028500166398009008631cc00280a7001231c41fb8c6d0252177c2c18015027232b416789e718aa0066637822f024207ec3798c0d050a01bc412401587e600546368c7107e631cc002800902520fdc3188019001a0e0c1b48ae5009d00665c18c73014e177c33981210e5a19d419389e100ea020c09d833f08522d9453140158c4e423481e8fff1c1e172c77181d31f563c8c5a785d518da08fc00a8e230446120c5ff8de306ce00144628fc1003e02cc442860f1d2603a46388009025231cc1fb85df0682404c37d89271c4e0114006838302f6247c1b4835300a2123c24982f305da01646378ef7017e006424380b9022606c4803901b120e425414f802b003612c41a2401ba1920a2c00d4045970631cc33981210e5a04bc0a98675064e069c03a813b067e298c3f98af8808707e43138660805f07b406c402b814e0a0c21c80d4800b0024636812918e631c41fb80150bbe0014656816d13ce1cbc090806f123e0fcc3138c6f181a1bcc16784130b0610c42488bab15ca20942b18309065604cc071812703322052002c627005e31cc2ef8c6d18e200242c1804d03ee0fec051802b1042049c1a4833b079a0014213402b801231b46398c71009a07dc0d389030cea1bd41fd812f02a600541f9802f008a2b94021802b17061a246378c0d00aa0be419580290f5e0f1452680df15f20394364405598da069c4818b8318e200242c1835302fe298c06d813b013612ca014cb830d1200ec01487750e1e05441b28202809b31c46368009002a0fcc017804515ca04a463983f7024220b40a7835305f20bcc63786f3181a015c0048c6d18e20fcc00a802f025231cc1fb882d06a60bcc17c804515ca31bc3b88ced0242247c028805d0ad200ac2ef804d00aa12ca02bc48d00ad00ee63786f1091a06fc42787ad071a0faa017c62718da31c40048c730bbe04a41fb806f0ce6048405186750dea054c3968073008600ac00a8b830d12104c2c1812f034e240c01d8ae507820cac17c835302fe00bc531835901be04ec17782e9046612cc28787c90e720a042c6403b98e60024636812918e201bc33983f7025e1a2439681a712060c7c2ef812102a600ea021cc6d18e20fcc00a8b830d12002463983f70c62010c0228ae5009e054c0fb83fb0cea069c09786f51206029417c82f318de30345c6899501be02541e28308814b00246368c7318e20fdc318801507e6160c2ef8043008a2b9402781f7034e0b4c48186750dea0fec09780a302a6124c5c1868906a605fc53180db06b204ec119809b1812141c2848b8d079a037c0f983c505de31bc2c681c703062fa204dc5df0e7205040f081c6809f31b4318800902520484416814f06a60be41798c6f0de630340278057971a1eb2027c30916321f4c1928446809b31b463880090b06038c091840d028a0fe4351404598e22e0c344812918e60fdc2ef858306d235cc04483830e5e05740128141026e19cc39680a30cea08cc09786a3034e208402b827f15d611cc48180bb0ffa0cfc05e88b1084e0a841e4843e808718c401590c918da31c41f9903d1f823eac707823f002a388c791801f1f663f247ff85cb1dc61754111848317fe02cc3448e930012104c0948c7307ee074c5a78de306ce160c1a0908d00e601bc33981210e5a04bc0a98675034e1bd4481831f008a2b941dc83c10656404c7ea82f90c1631e41a9860f200e06bc80d8ea91d760a5c13089270a7a389c3718517212a0a7c0ee85a7217a1ee402684b300850116318812f18e6177c01dcd7315d60cfc238803b0965010e2878ef680772e0c20984e701fa04ec0938a6304aa0e74149402b98da31c41f9800918e612c41c0862b101e05f41b483530ad6153424782ed03f20fe41f1401598e60024636802b002a0024636812918e231cc1f9809b0c4e260200acc6d18e200246398583025201c41f98ddd092a005417d85df00861a245c18045011200940528af7015e00ec1c283830e5e116c4df872d016100ee6388b8315ee02bc06181f70146013c14c803a8187)) (q (ReplayFast.packedGroup 6 0x2b2c34488f10b92118c1d5864b08120cbc15c81250f261e4444e87bd056e106c4aa89430786331c2bd8b87083100ae6398e4f005600b60028958805731cc727802998da0014012c62b0f62398400dcc6f016d00260028c6d0012002c4be801b07f231cc5658bdb0169006e63680050012002c00d8c6f12fa2e442e780231a8e2bdc07c40238c4612e459f401b98da0014004800b12be21742038ba718e62e444bb8bdb0b9e006c3fb8b830fb607e46c085b6803725f405a873d038500260028c6d12b2377400d8bc5172225f4004401b83f212a200cd01314b200cc81e8ab501d9005680980328017173c31381f90f2e2e0c0bf817b02ee3604229400996ee2e0c255817f068500166368009000a002c00a84b30b9e31c42c18129115e0dbc3c28dfb18de305c202840305620c3c379806f00322b944c48961074e0f3200cc3cb076a13d41cc83a309d900566368009000a002c50d8c7102520dbc2c185cf096607e431384a1002a189c0fc84b30b9e286c63881290b0601cc038806f056205842568c6f182e17ac2f284b7034e0b24169801b00322b94247877115fa155c355838b1c350066638836f094e0c141624015804a2b9400c8961088e31bc0118161007e005200ccc710252286c0fc84b30b9e12840128493091e2b94313858318120f341ee83d90046006425b86f3034e29f416482d30036087443286ab0c210096638862706de160c2b383cb0dfe25841a58023181a1e1c253846d080a0e7c187402398de052c17985ef00f1006e16483da803307e425985cf1c1600d4288851315f9002e0048c7118da04a400580191bf61014158872f007d0066636800918e2160c00580670032075c3138165059e27a45d58c6f181a1bcc24885630a1900666368c710016019c0048583003205fc664801b0c4e31b400c8cc902f605fc0048025005231ba00dcb830d1212dc4788c6f01f60c0a00cc00918da31c400281290016019c3448b830046056400c8b830d12160c25b88c911e231bc07d88508033189c50d8c710b060d4c17c82f318de006460686f312060af40fd81f701ee358c39782ab07420e6a005c01b03f2002425985cf18da04a40028acb18e2160c45787851bf6189c6378c17080a0ac4397814f00de05ec344802b1bfa2e0c38880230de6002c47b81c0805731bc3138b830ed2008c3798e1b0fc200843668a4d05260f1435d88b7095d006e636801b02ca2e0c344817f000a2b2c01584b70cfe0a6c157817918de02ac0af8c4e805731b400d817b001200ac636801b02ca05fc0bd8cc90c4e0092015cc6f0c4e00a60948160804b31b40048005025230345eb802914361a245c18023159607e40b081a704860064531839700420c7c48b80df131622dc0128aff17ce2f82014cc6d001204a43188c37185a00946378160804b31b41f98005143600240948bd70de61a245c1802303f20ac41218995004200f41c28c1b0d59006e636801b000a0024012804b000a31b409a89110de6303442687111596162c0054025943631045658c710b061b9c3448b83075623c43fb8023102602d425b867f0e22192c0bc898b18de214445b88e50f261e44543886710561d643b086c6801707e42cf800b17d1006e00d800e803b0cb4093401b8c4e31b4002835305f20bcc3b480198d122e0c0118c6f17ae0a4c5658021063e1aec4c58a4d116e0ba42464005801231b46388583000a019c00c83df003631cc19e847907a220b4094818e803731c41a5836d0371006600c80090899006600c800918da00146398c7107ee160c094801b02da0abc14d882d0dce028c33e401b8d1223c45c187f701f6019c2ef818f03ee279c05186e7027608c414882e4803331b40048c73000a04a463883f702b22e0c00d801902fe05b40be817b199220b4339872d02a619d437a8025131606fc26d802915ca189c00e8b150e4500a63138d72804b0064636801b17060d7200ec689025e090c18f83590e6d00666368009000a04a4638801b18e60fdc2ef818f001a054c0fb89e707f619d400e86f515ca125400c83f10c4e00ac5c1868906a604bc6b381a705f218dc481832b078a00a200cc62718da31c40048c73000a0fcc094868917060fdc0c7800d03ee0fec2ef89e7003a2b942478ced0cea00940a9801b06a604bc6b381a700320be4481898b149a0f1401d402b97061a24315835106a604bc0d38c6f05f218dc481884f078a1232012c4b10c56203c2b580c50a9a0f8a00ecc6d18e22e0c344800902520014639801d07e200ac1c283830e5e271c00b8673004900ae63983f30c4e0da200ecc6d001231cc00283f3025231c40338583076a0e141c1872f0cea189c00cc00918e631c41fb872d18da04a4339800500ce160c1e68b83003a1e5c1a9812f0d46359c0d380c515d611ec23980bb12060cfc06080bd00b6045c0298115011607a40f386b90b8a141c00c402595a200b200dcc6d18e22e0c344800918e600141f9812907ee019c0ac85df0b0618c400d817f02da05ec664882d0ce61cb412180a30cea04bc35189e1063e0cc41ac80fb0dea11cc09d8737046600946b98ae509261c8c4b083cd07e20fb46338afd00fe11c2012cb830d1231c4033858315d6271c19f83f1079a071c2828068803718c46368c7117061a24004812918e60fdc002801d0b0612ac1a982f905e6) (ReplayFast.packedGroup 6 0x2f3c4f888e504e20004637867b032d01366368135009901466048c7112fa23b4036871112be0ca45c88af1054d00ae3138043001e31c4636804d0dbe00aa027c9fd056e106c6e0404d809a003c638800500860b82026c00f18e21ec2021c0430097001453880458af231ca021c627001e31c44be8b83007631cc54b8af713e500fe0cd8858801f003c01dc0050af1007e1498724800f188c0b982cb02e60bdc1c083f90c46063425c856b0bce31fc16b8006801f003c00f803b18e600141a7862318da0fe40028d8f04ee29340be838f025e02d201ec7110dbd007e01d83f318e60fe40078623070200146378b1100760d3c3798c0d18da05f42be8d8f1c2609dc526801f084600fc232401f98de1bcc41d8c0d03662bc45c2855d069e00f4563846f15ca2e34149883716f2166c3298b8f0dfa007c0b8858c807f2b945c6403d91f61f5c422877f025900ee0078a7118e500be3658718804b293436589b0801f003c636401b825a1b4c18f400f80360014007802f004a132a017c34f15e200ba00fc6f305f22e5460786fc801f00943138bef000a006c012817f069e189c63983f918de20ec60686f3003e00940bf800e803f09dc3fc8325037e28d409782bb071226c200dc0250c4e31cc0028a9715ee00ec012862700362fbc636401b98da00947918fab1dee383c2e5800518de134412d8b4f18e60fe431385cd1a0642845248c17152e2bdc84690c91ffe05fc0d38859087a031415d8e2305f20bf411f86f31006088c75483131c0e216c20f8bff0ef2180445983671f66362400d8029003e31bc379880306262b647008713011e317a00fd03d0d46183c239847b079e185c12781bb174616b48608c4b124e007c80382cf1d2610543c18162807731b40d38903005208ec017c27717061a7a014c62707f204bc36589a8804b31cc1fc8005005231b409a8024805323b413b86e70d121fdc5c18877140e26144198627025e1d22012c00518de1fdc67a4023922a2aba00fccb5052d006e809860a802b31b40eb80670a19004e2308859070a066c2ad8664801327b403d40078a9a004a002c1f9002a001401788af18dd0016313801f002a173c00287b1000e2bdc1de80430b25001e00d801f005200540178c6f000a2b844af8023080e0fe463684f10e221fdc5c8803f1b32300400380150046101400485cf000a31b400f802f18de006c0148407007e305c2c984c306ea24244028cd9020211d401f8c1704ba31bc18080ef15c2257c1f48b91055604b40a38a7f02be28f437a8773024e280408e817504be2a3c398806104ce083c24a83d9037a155c234892d08fd001e01d800701a600f43c98791004a1f2c4948b21093217d440f81890f9e27442cb86cd0dde15c432f403d91e200f2003c02915c2257c1f48b91055604b453f80450052001c1ff404585e6098a021c6ef013100ee3fb803a807f37c440b4023802a00bc637801b09e2001400f80290e22257c3fb88f11722173c2dd892100462d2434380991be21ba4096803b165e2ca43e5803d8d121d0201dcb81186a10ca01bcb830bd100be00f8ba70009007e00a800900361fdc002862706f1006e002801518da002400d8ba70c4e31bc00f840508061b9200fcc6f05e6189c2e7891d0b6e248404c84c10dea1b9411281a7043e148a00dc6271722173c639801b08f20fe45388a97066a248400f830d16ee31bc55a8e44804b106c5988024805b173c31380dd0e7500a638888f10d05009650b841a802b189c00a401b98e60cf418d4015800a25646368005001200545c1897d13ea0ddc012817d0a9d00560028c6d0036005200fc4c3180d006e62087b115ee18c400d84b1004900560028c6d001231043188d4d002a307c3d8801b970617a43f983251c8a31bc0f685a0802b2b845c187b112fa367c5c8895f181237c401285e90fe60c9468a4009800a31b4004801b002a06a4004801b089900560fc86270cc231cc00a401b805a189c002801f005631b400d8005003e00a2015c97d170627d2014cb911c8a38745788a310729007e01480050c6231b400f40298c6200146a68b83005200ac0148d4d0de600145c187b115c217a43f9834c805731bc0f685e90b4100a6636863102fa00ac00280090f6231cc60686f316aa2da42588d4d15c2177c31883f9069a1f4c048879b0276146427584e70a660cfc014402b98de2492014c7e308a900865658c410d1223c43fb87fb0c3e25f43ec8b831b1900263138c6d001200140108dbf09122b2c4be89e901690086313801f83f200560d3897d12060b3c010893f07cd00260028029005631cc00483f917221cf45c187f70c6236043314009805631cc1fc8fff0b9e0014014897d172243247d58e0f0b963b8c0e985d518da08fc0048e230446120c2ff8f230c4e07e45ff892113321804749801f06ce2e0c7d98d8916e6066c5f7835318de3bdc17c8487005e0334068846706c616cc81e84c9002900be015862718e607e401483f90b9e2484002897d17222e0c5b9819b06a60be46368bef18de1a2448e8c1700122b844af8df10e561dec6a8812d025e21ba015c02915e200144be8b9115c2257c60484211be22ddc5e48d1480530014636802b006e00ac0028029005d00de3118e6b15c2257c6cc89890dd21bbc5c8897d1b7e356c1de8b1b00fa03d2017c19106c2))) (q (q (ReplayFast.packedGroup 6 0x31bc00c80010ffe338200ac2f318de000400180150dc209ca00ac0150002004c16881f914ce04e42e782f318de1bcc66480190006189c0aa8401098616f40a68b4d0c9a36cc69481a30dda00e4348805e802b000400981f905a21cfc05585cf027200d453382df05e631bc3798cc905f2006c00c87f70006189c0328909056204845a68db51962055c5c1863d188236e4012884d029a162c14088a9000e023418b84e908660b1c1c28c71002a0072003cb8300720494526869101ae001a013c7d3098900660008080802f2b846428abe801b039c36d40038002004c0fc82d10c4e31cc1fc85d312ca11f40548d77004e04ec292833f11fe01dc093802b01fe012402380030dce06040cd86bb0e8a2bac00b8019070a261c006402b8002004c63983f9004e259426e800100260b446398d7703f2174c1fc847d0152149447f802700ee049c086810f02b233dc03f801f00d500a66378c150d6a068a012cc6f109a1c1a00dcc6d000212e43138da70b5231bc01280010c4e0b440be81f907f2006c6394025896e321a00fc0010052009404080130b9e189c0fc801f124231bc16885f318da2f6c17d894b033617645c180370aea008463888cd02a6170c66e813b18e634344088681072100962e7801f03f20b443138703035607c4012802984fa31b2012c9210be631b4010c17b196227842ba401f8806101400f882d18d9007e313894b05f631b200dc2bd12e601f416a40198e5a2894090401798e60cdc3f540099dc63264004823c8027010463640058e521b0a000c00500262b0c0228579136202ac000847907f238c2009c0450002189c23c83f90af238c405589b1134626bc35486a2801f295467c86fb052a185c0078cf11746004c6258927051e40f480d8c4715323c8c115400b815a282c005400d801a0882009d0c1070d003e864824e800300040fc400b9faa3f5c30a81e5006209b46404007803e04b2000c0010c52001c002800b0c0a04042bf400b800a001c2e38c6d000a004c00380011882002c1fc85b9148a003c3148a490bce17b454b84c3188e23b409786a31a7a04b400b810906e6255c03681d4802f23b469e8277004a161a009c0070002001428f800f800e238c000400b800e0014637883500023104476862911ae238c16d80070002238c0028d23188223b4314800b152e17341fc84b30986376460b8c6d00da13f40978c6f106a235c636806d0759002e000800711ae238c0028629188231cc56584df11da1b645ef80f10bc62fc46398acb000a001c47686d917be137c43a8c6f106a00041524007800e004c000800b17822f14002800f11f61a245c183970f5e1fa46368b53005a2c8a003c007000a005c009800100162f045e4801918e21a2447d834f0af22b84639827112be1c2c15b86a912fe20045a58b91078a1c12003c0170026000400580050c522f24010801b07f218a40038381187e125a010c4f307a9006e6388c6d101600f4481804f1381005e000800b178a2e0c00b819b00360066636800f002e066c002800b000218a401d817b02ee31cc1518277069e293400c812e803717a46384019970623ec458801a802f31b400080130c5227ba009c005001e23ec00b801300420e5a009c005001e002c0008c3f002e2e0c34488fb04ee30dc2ae8c6f17822f2c5e48629096a15e45268c73003e0fe42e6841b00261db470d87d5156e15bc636817b02ee070c0558337024204142914017801e2e0c344800511f631bc000800b17822f2c379801706ca0c5200bc005001600040078bc918de12d42bc8c730b9a30fc1fc8277149a1bcc5c1868911f630dc2ae8bc1179618a4009890f00322b4400f841b00522adc2b786d3002e04b40ef82288053108c351851518e1007e08d80eb073500662bc8c73149a2e0c34488fb15d6271c00f801b01be284429c84410735004e63786f30d12162c34e88991126085468489c700262b44431812d104e150c5934013822212ec1cd400b809631b4009800b0031008601f8c6c8033003c00285791ffe3c8c7d58e0f0b963a4c1268e0704b22d3c711820915a62ffc300836718e62e0c009897d2192000431483f90b9a2a5c5248d0315ee360460b8b53033616846368df112be22cc2278d890d2a006c097801880371a2447d855b0035007e57584711361004e6368013001e2e0c344800511f609dc63880010c5200ec63983f9152e292426085a1025e159460b835902a6037c5268af91362110422188b10e6e0e6a009cc6d00420fe40078b830d12001447d8c71000218a454b8af7096604bc0098ab915761c940178aeb0642007a009cc71000218a401083f9025e003c5c18689000a23ec81e802910b205fc1ac80130da626c2014c00f18e20004314802107f204bc54b84b31e463eac70785cb1d2609347038259169e001444b8bff0c0200ec7ff836717061a2447d82772192388c11f89b10052375475486d3149a22cc1908d890d16404c0e78032803f007c128877f16a6110445a812c80430014022400f83fa0006026802b0202010c0078c7100560014636804d11da0144021800500562104636834f009a003c6388021106200044198b830ca9014603680510e2220c40298655069e227424f812480a731c44d68b41169614c2000c8a112fa00045c182e70f49008642088ed00421fec4be87f718e6) (ReplayFast.packedGroup 4 0x1400583751521002e6378911004a36e437987f71706002c57088e9084a067a005cc710e5e1d9c00582e90019003e31380010026001c4a5817702f60ac40b2801b00321fdc2e7800303f20b4450d8b4d143a28646588a4915ee027c04b85c30be2091409d8029011a003a003c01b00321fdc00080130b9e000c0fc82d10c4e0bcc00a8007169a287450c8af7005202340a789090b8604ec00740078c4e000400981f905e631bc60a801f0de6332417c85cf00320b44003815310961c842c58dcd046a22b400285f104622b945708287026231c43978767157e11dc20182b1090a17140c7806f0ae6008a003c2f318de1bcc17c801b0032007400384af17062934050400f97062934417868100132334408400785f20bcc00a8e93003a001c00d801917062934004400b98de1bcc53b87f71706293400586cf11c607642528b6e801737341ab8355118e2ff2004cb0f162e31d2003c00100263b8c77b801f1c46065447e8dff0baa120c63786f3003600643fb908d0006133c80982590c4e42845d384f10fa231c47e08ea9000a33fc66e80091ffa09d46f18781000e1fdc46e8b83004d001e2c5802b005a005c7d58b83149a193401381a1000e31040058467113e0fd4007402d8de62fd4358845680572a1456a86ac802f120400b401d85e6)) (q (ReplayFast.packedGroup 3 0x6c00c8cb11882024c043832f001e1c8432f85cf00060b4449080210e660e1452787671605001600786270002004c003894b02ee05ec158801b00321fdc2e7800303f20b440028b491242193401b8c710012173c49087f7006e31c45a4809f012e170c2f886f5048a04ec1098c4118a620bc43c8a4d0ece0bfc1594009905a32c448480210e5e0cb44c58a4d0ece021419787bd02b22572002c00f0c4e0004003894b02ee05ec15881650032000c00d81f9003e31bc4888c15000a000400985cf05a2170c09d81f90c4e0064003894b02ee05ec15881650036000c5c187f70c9a00a44908681001205aa002ccb1004a) (ReplayFast.packedGroup 0 0x198da189c0008007129605dc0bd82b103f200140a98939182e))))))
private def done : ReplayFast.Store4 × Nat := ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem outputs_ok : [ReplayFast.get4 done.1 8, ReplayFast.get4 done.1 0] = [0x8900080200000005000a000000000080020084000000820000004000000, 0x8900080200000006000a000000000080020084000000820000004000000] := by rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem collect (f : Nat → Bool) (c : Claims f s0) : ∀ m ∈ [0x8900080200000005000a000000000080020084000000820000004000000, 0x8900080200000006000a000000000080020084000000820000004000000], Replay.Sat f m := by
  have hs := ReplayFast.good4_fromStore2 (Replay.init c)
  have hg : ReplayFast.Good4 f done.1 := (ReplayFast.runProg_sound (st := (s0_4, ReplayFast.get4 s0_4 0)) 7 13 hs (hs 0) pr).1
  intro m hm
  rw [← outputs_ok] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact hg 8
  · exact hg 0
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveBranch1 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 ≠ (z 0).1) ↔ False) → False := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8900080200000005000a000000000080020084000000820000004000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x8900080200000005000a000000000080020084000000820000004000000 (by simp)
  refine peel_all [26, 53, 59, 86, 91, 101, 115, 157, 159, 172, 174, 205, 215, 228, 231, 235] 0x8900080200000005000a000000000080020084000000820000004000000 hsat ?_ (by rfl)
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
    exact (j14.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 57 ≠ false
    have hv : Q7.OrbitH7.ext p d 57 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 86 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j15.mp hpred)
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
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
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

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveBranch2 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 ≠ (z 0).1) ↔ True) → False := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8900080200000006000a000000000080020084000000820000004000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x8900080200000006000a000000000080020084000000820000004000000 (by simp)
  refine peel_all [26, 53, 59, 86, 91, 101, 115, 157, 159, 173, 174, 205, 215, 228, 231, 235] 0x8900080200000006000a000000000080020084000000820000004000000 hsat ?_ (by rfl)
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
    exact (j14.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 57 ≠ false
    have hv : Q7.OrbitH7.ext p d 57 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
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
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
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

theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14
  by_cases e0 : ∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 ≠ (z 0).1
  · exact collectiveBranch2 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 (by simp only [e0, iff_true, iff_false])
  · exact collectiveBranch1 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 (by simp only [e0, iff_true, iff_false])
