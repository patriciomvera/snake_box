import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1722d454839)) (.fork (leaf 0x1ae1dc2c857) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1e6394718c3)) (.fork (leaf 0x15e27c4888f) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1de37c6788f)) (.fork (leaf 0x1ce1dc33827) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x7)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ae324638c3)) (.fork (leaf 0xbe16c2b84f) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1e23bc678af)) (.fork (leaf 0x1b627c4d88b) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ee37c6b857)) (.fork (leaf 0x1ea1d432835) (leaf 0x107607262))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xde19c27847)) (.fork (leaf 0x17e2bc5388f) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x1b21642a849) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x720d412815) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1aa25449815) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1b6354698c3)) (.fork (leaf 0xda1ac2682d) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xd613425843) (leaf 0xba1540e815)) (.fork (leaf 0x1762b4558a3) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1a23346284d)) (.fork (leaf 0xda1a432845) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1ba36c6685d)) (.fork (leaf 0x18624c41803) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1762d459893) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 43 [44, 59, 107] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1822f45d8ad)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1ea394628a5)) (.fork (leaf 0x1a224447889) (leaf 0x126645488)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1a233c64851)) (.fork (leaf 0x1d21a432829) (leaf 0x12d82a))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x11620c05803)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1d236464889)) (.fork (leaf 0xce19431843) (leaf 0x12681c))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1be3746d85b)) (.fork (leaf 0xfe1ec3585b) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1da3345688d)) (.fork (leaf 0x1622bc56831) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1a631c61883)) (.fork (leaf 0xc21742d855) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1f23a473869)) (.fork (leaf 0x1422644b889) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1b23544a855)) (.fork (leaf 0x108a0f) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x7e0dc17827)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1be344678c7)) (.fork (leaf 0xde1a433847) (leaf 0x129822))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1c22844f891) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1c237c6789f)) (.fork (leaf 0x1962ac45883) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xb1d5c2b6)) (.fork (leaf 0x1ea2d452895) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(prev h 0 4 (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xee17c2b817) (leaf 0x11d88a))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x19e27c4780f) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xe21a433829) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x7506a)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ce35c678c7)) (.fork (leaf 0x10aa13) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x2023c4778d1)) (.fork (leaf 0x1ba2844e895) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1021e43b869) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xd219c32863)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x17e2dc5789f)) (.fork (leaf 0xf617c2d81b) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1d239c728c9)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1e635c698c3)) (.fork (leaf 0xde1ac3384f) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x13a26c0e81b)) (.fork (leaf 0x15a2ac4682d) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x14227c4e899) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1fa3746a89d)) (.fork (leaf 0x11e23445883) (leaf 0x114e22442))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x1be36c678cb)) (.fork (leaf 0x1e62dc59893) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 43 [47, 59, 11] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 45 [47, 61, 13] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xc21642b819) (leaf 0xc658523e))) (.fork (.fork (leaf 0xea0f41a833) (leaf 0x1de3a4738a7)) (.fork (leaf 0x16625c49883) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1c234466891)) (.fork (leaf 0xe21b43584d) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xb214424809) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1722a452889) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1b633c658c3)) (.fork (leaf 0xd219431845) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1f23d4798d5)) (.fork (leaf 0x17e2844f81f) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1c23746d8d5)) (.fork (leaf 0x2022043c871) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1822c456831) (leaf 0x153876)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1ca334628c3)) (.fork (leaf 0x1ba1742d84d) (leaf 0xd4da2342))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1b62744d893) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1be3646b8d3)) (.fork (leaf 0xf21d432855) (leaf 0x1318b2))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x720dc1a833)) (.fork (leaf 0x1622bc5388f) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1de37c678cb)) (.fork (leaf 0xee19c31827) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x2023f47c881)) (.fork (leaf 0x1c22844e821) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1be35c6789f)) (.fork (leaf 0x19a2744888d) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xb5d64234)) (leaf 0x3d85f0b816e2c853096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 58] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(prev h 10 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 103 [101, 111, 119] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 128 [126, 124, 64] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 1 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x17a2ec598ab)) (.fork (leaf 0xae14c23817) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1d2394718c5)) (.fork (leaf 0x19e27c4788b) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xf21a433865) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x5702e)) (.fork (leaf 0x16a2b4528a3) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1ce35c648c7)) (.fork (leaf 0xbe16c2781f) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1de39c6786f)) (.fork (leaf 0x1422744d895) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xf21dc2b837) (leaf 0x10960b264))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1de2fc5782f) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xf61742d81b) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x13e2644b893) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1e635469893)) (.fork (leaf 0xe21bc3584f) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xbe15c0f817)) (.fork (leaf 0x1762bc5588b) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1da3446688d)) (.fork (leaf 0x1ca1d436865) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1f23dc798e7)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1c23746689d)) (.fork (leaf 0x19224444809) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x1be35c678c7)) (.fork (leaf 0x1762dc598a3) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 93 [94, 89, 85] (by decide))⟩,⟨(up h 43 [41, 35, 11] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 45 [46, 61, 13] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xf21642b855) (leaf 0xc4581300))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1de3a4738e3)) (.fork (leaf 0x1a22c448889) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1a233c48851)) (.fork (leaf 0xf61bc3582b) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xd212423809) (leaf 0x12222408809)) (.fork (leaf 0x15229c52889) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x19e3346588b)) (.fork (leaf 0x1c61ac32863) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x14227c4b81f) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1be36c6585b)) (.fork (leaf 0x2022043f879) (leaf 0x10e615266))) (.fork (.fork (leaf 0xc214426811) (leaf 0x17a2d44e895)) (.fork (leaf 0x1622bc48831) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x19a324628c3)) (.fork (leaf 0xfa1742d855) (leaf 0x123816))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1f23a472869)) (.fork (leaf 0x13e2744d88b) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ea35462855)) (.fork (leaf 0x1021c434851) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xda1ac1682b)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1de3446788f)) (.fork (leaf 0x1ce1dc34867) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xa611421803) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1822844e891) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x15a2744688b) (leaf 0x1378be))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x11a804)) (.fork (leaf 0x17e2dc59837) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 1 0 (by decide))⟩,⟨(up h 91 [89, 95, 27] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1d239462865)) (.fork (leaf 0x11218f) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1e2344678cd)) (.fork (leaf 0xf21a432849) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x2402803004003004)) (.fork (leaf 0x16e2bc548a7) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1d232463889)) (.fork (leaf 0x1021842c821) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1b235c4c859)) (.fork (leaf 0x1021e434859) (leaf 0x1338b6))) (.fork (.fork (leaf 0xc214427811) (leaf 0x2023f44087d)) (.fork (leaf 0x1622bc568a9) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x19631461883)) (.fork (leaf 0x1b616c2981b) (leaf 0x122814))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ba35469855)) (.fork (leaf 0xde1ac2782f) (leaf 0x130830))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x7a0d416825)) (.fork (leaf 0x1da2f4588ad) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x14227c4e821) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x13623c45883) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x1ea3cc728e3)) (.fork (leaf 0x1ea2e45a895) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x17a2b44e83d)) (.fork (leaf 0x1b21642b819) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1de39c71867)) (.fork (leaf 0x13a2644a893) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xda1ac3282d) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1ba3346584d)) (.fork (leaf 0x1ca1d432863) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1be2fc4f897) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x12622c41803) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x16e2d4598a3) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1aa334648c5)) (.fork (leaf 0xc217c2d84f) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1762744d81b) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1be35c69857)) (.fork (leaf 0xfa1d432835) (leaf 0x106605262))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xba15426845)) (.fork (leaf 0x17e2c45782f) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x19e32c4784f)) (.fork (leaf 0x1ce19c31827) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xca12422843) (leaf 0x2023c470881)) (.fork (leaf 0x15629451883) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x19a2744680d) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xb7d68236)) (leaf 0x1722dc4c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 2 2 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1722d44c839)) (.fork (leaf 0xbe15c29817) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1e639c718c3)) (.fork (leaf 0x19e2bc4888f) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1de33c4784f)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xca15424845) (leaf 0x4f01e)) (.fork (leaf 0x16a2a4528a3) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ae33c648c7)) (.fork (leaf 0xbe16c2b81f) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xf21dc33857) (leaf 0x1328b4))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xda1ac2684b)) (.fork (leaf 0x15e29c4782f) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xf617c2e85b) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1aa2744c895) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1b635469893)) (.fork (leaf 0xda1942682d) (leaf 0x12f82e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xea1541a815)) (.fork (leaf 0x1762b45582b) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ba3446688d)) (.fork (leaf 0x1ca1a432845) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1c23746a8cd)) (.fork (leaf 0x13224444809) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 43 [41, 47, 11] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 45 [46, 47, 61] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xc21642b855) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ea39452865)) (.fork (leaf 0x1a224446889) (leaf 0x126e4648a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1c234467851)) (.fork (leaf 0xf61b43582b) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xa212423809) (leaf 0x14620c11803)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x19e334658c3)) (.fork (leaf 0xd619431843) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x14227c4d897) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1021fc3d86f) (leaf 0x10de14266))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1822c457891) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1c634c61883)) (.fork (leaf 0xc21742d81d) (leaf 0xd259d338))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1d239c54869)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ba3544a855)) (.fork (leaf 0x1021c436851) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xee19c1b827)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1646c1580))))) (.fork (.fork (.fork (.fork (leaf 0x2342681d01e03806c0900a) (leaf 0x1de37c688cf)) (.fork (leaf 0x1ce1bc34867) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1c22844e899) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x13a2444688b) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xb2d5e2ba)) (.fork (leaf 0x1ea2d44a835) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 29, 77] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 0 6 (by decide))⟩,⟨(up h 90 [74, 122, 26] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x1ae15c23817) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ea3a472865)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1a233c668c9)) (.fork (leaf 0xe21a432829) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x2102202402803004)) (.fork (leaf 0x15e2a4538a3) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1a232463889)) (.fork (leaf 0x1021842e821) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x2023c4688b1)) (.fork (leaf 0x1422744681d) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1b235c64859)) (.fork (leaf 0x1021e43a869) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xe214427849) (leaf 0x2023c440871)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x2023045f8b1)) (.fork (leaf 0xf616c2981b) (leaf 0xced96242))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1d239c72869)) (.fork (leaf 0x1ae27c4b893) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1e636c698c3)) (.fork (leaf 0xfe1bc3584f) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1422741081d)) (.fork (leaf 0x17a2c4568a5) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1822844f89d) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ba3344e85d)) (.fork (leaf 0x15623445883) (leaf 0x115623444))) (.fork (.fork (leaf 0xb215422815) (leaf 0x1ee3cc6b8d3)) (.fork (leaf 0x1e62ec59893) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 43 [35, 11, 107] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 45 [41, 61, 13] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1b21642b849) (leaf 0xc758723e))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1a626c49883) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1e234466851)) (.fork (leaf 0xfa1b435865) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xd216424809) (leaf 0x13a2340e80d)) (.fork (leaf 0x1722c454889) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1a23346584d)) (.fork (leaf 0x1ca1a432863) (leaf 0x12781e))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1c23746d89d)) (.fork (leaf 0x20220438841) (leaf 0x110619430))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1da394568a5)) (.fork (leaf 0x1e22c456831) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ca354628c3)) (.fork (leaf 0x1ba1742a84d) (leaf 0xd55a3344))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1b62744d88b) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1b235c4b857)) (.fork (leaf 0xf21d42a835) (leaf 0x105e04262))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1722dc1c837)) (.fork (leaf 0x17e2c45788f) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1de33c6588f)) (.fork (leaf 0xce18c23827) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x2023e478881)) (.fork (leaf 0x10e1a1) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1fe37c6789f)) (.fork (leaf 0x19a2b44e88d) (leaf 0x138840))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xb6d66234)) (leaf 0x1722dc5a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 50 [49, 52, 114] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(prev h 10 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 1 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x17e2ec5989b)) (.fork (leaf 0xbe15c23817) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1da3a4728a5)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xd219c32829) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xae12423843) (leaf 0x6604c)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1be17c2b84f) (leaf 0x12589a))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1ba2744d895) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1b235c6a899)) (.fork (leaf 0xee19c2b837) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xb215c2a853)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1b61742d81b) (leaf 0x121892))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1e23a4738e5)) (.fork (leaf 0x16e27c4c897) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xe21bc2782f) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xee15c1b817)) (.fork (leaf 0x1da2c4568ab) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ba3346284d)) (.fork (leaf 0x1ca1b432845) (leaf 0x1288a0))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1f23dc798b7)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1ba3546689d)) (.fork (leaf 0x19226444809) (leaf 0x114621440))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 43 [47, 35, 11] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x1b21642b855) (leaf 0x11f80e))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1d239c718a7)) (.fork (leaf 0x12e25449883) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1e2344668c9)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xb212422809) (leaf 0x15222414809)) (.fork (leaf 0x1d22a453889) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1b6334658c3)) (.fork (leaf 0xd619c31823) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x14227c4781f) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1b634c4d85b)) (.fork (leaf 0x2022043e879) (leaf 0x134838))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1be35c4f897)) (.fork (leaf 0x1e22c4568a9) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1ca324628c3)) (.fork (leaf 0xfa1742d84d) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1d239454869)) (.fork (leaf 0x1b627c4e89b) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1ea3544a855)) (.fork (leaf 0x1021c428831) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1622b41882d)) (.fork (leaf 0x1622bc5582f) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x19e32c6388f)) (.fork (leaf 0x1ce1a433847) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x14227448821) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x19a2b44688b) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xb4d62234)) (leaf 0x17e2dc4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 87 [88, 85, 23] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 1 3 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x11e80c))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x14224447889) (leaf 0x125e44486)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1a233c66851)) (.fork (leaf 0x1d21e434865) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x155ea4290))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1d232462889)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1b235464859)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xe214427811) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1622bc56891) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1c631461883)) (.fork (leaf 0x1b61ec2d81b) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1f23a4738c9)) (.fork (leaf 0x111197) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ea3646a895)) (.fork (leaf 0x1de1bc3582f) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x15a29416825)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x112a23)) (.fork (leaf 0x1c22844f899) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x19623c45883) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xb0d5a2b2)) (.fork (leaf 0x1ea2f45a895) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(prev h 0 2 (by decide))⟩,⟨(up h 90 [94, 74, 122] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1822fc5d8af)) (.fork (leaf 0xc21642a819) (leaf 0x120810))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1ee39c638a7)) (.fork (leaf 0x16a2744a893) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xfa1b43584d) (leaf 0xfc5f125c))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xde13c1780f)) (.fork (leaf 0x1762bc568ab) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x19a32c4684d)) (.fork (leaf 0x1ca19431845) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x18622c41803) (leaf 0x11161b434))) (.fork (.fork (leaf 0xb615429813) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ca354668c5)) (.fork (leaf 0xc217c2b84f) (leaf 0x124818))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1b627c4d893) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ae34c4b857)) (.fork (leaf 0xea1942a835) (leaf 0x106e06262))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xea1942a845)) (.fork (leaf 0x15e2ac5382f) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1de33c6384f)) (.fork (leaf 0x1ce1bc33847) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xca13422843) (leaf 0x5)) (.fork (leaf 0x1c62ac51883) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ce394718c3)) (.fork (leaf 0x15e2444788b) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xb8d6a236)) (leaf 0x1822e45a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 21 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(inc h 2 4 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1f22e45a899)) (.fork (leaf 0x1ae1642b817) (leaf 0xba56d236))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1e6394718a3)) (.fork (leaf 0x19e27c4888f) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1be33c4784f)) (.fork (leaf 0x1ce19c23827) (leaf 0x12b826))) (.fork (.fork (leaf 0xca13424845) (leaf 0x87)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14f69752c))))) (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ce324638c3)) (.fork (leaf 0xfe17c2d857) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1be35c4b857)) (.fork (leaf 0x1ea1d42a835) (leaf 0x10760740c))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xee19c2b847)) (.fork (leaf 0x17e2bc5382f) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xf21642a819) (leaf 0xca58d240))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x16a2744c895) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xe21b43282d) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x13a2540e815)) (.fork (leaf 0x1762b45588b) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1da374688cd)) (.fork (leaf 0xd219422825) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1fa3746d89d)) (.fork (leaf 0x18628c41803) (leaf 0x13583a))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 43 [44, 11, 107] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 58 [42, 26, 122] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1822f45d89d)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ea39462865)) (.fork (leaf 0x14224446889) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1c234467891)) (.fork (leaf 0xf61bc3686b) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x12620c09803)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xce19431823) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13ee764ea)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ba36c6985b)) (.fork (leaf 0x1021f43d875) (leaf 0x10d613424))) (.fork (.fork (leaf 0xc214426849) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1622bc54831) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1a632c61883)) (.fork (leaf 0xc21742d84d) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1d239c64869)) (.fork (leaf 0x1422644a889) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ea3746a855)) (.fork (leaf 0x1021c437869) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xde19c17827)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1a233c6388f)) (.fork (leaf 0xde1a433827) (leaf 0x1298a2))) (.fork (.fork (leaf 0x10210418821) (leaf 0x10ea1b)) (.fork (leaf 0x1822844e899) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xb255d2b8)) (.fork (leaf 0x1ea2d452835) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(prev h 0 5 (by decide))⟩,⟨(up h 90 [82, 122, 26] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1ae1dc2b847) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x19e2bc4780f) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xe21a432849) (leaf 0x12c828))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x79072)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ce33c63847)) (.fork (leaf 0x1021842f821) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x2023c4748d1)) (.fork (leaf 0x17a2844e88d) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1c23646b859)) (.fork (leaf 0x1021e43b839) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xc214427849) (leaf 0xda1ac32863)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1b61ec2f85b) (leaf 0xce595242))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1d239c728a9)) (.fork (leaf 0x16e27c4b893) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1e635c69893)) (.fork (leaf 0xde1ac3382f) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1da2b45582d) (leaf 0x160eba572))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x14227c4e891) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1fa3746689d)) (.fork (leaf 0x13623445883) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x1ea3cc6a8d3)) (.fork (leaf 0x1e62ec598a3) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 43 [35, 59, 107] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x17a2d45689d)) (.fork (leaf 0xf21642b849) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1a625c49883) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1c234466851)) (.fork (leaf 0xe21b43582d) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xd214424809) (leaf 0xba1340e80d)) (.fork (leaf 0x1d22a452889) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1b633c6588b)) (.fork (leaf 0xd219431825) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1be2844f81f) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1c23746d8cd)) (.fork (leaf 0x2022043c841) (leaf 0x110619268))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1622b448831) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x19a31461845)) (.fork (leaf 0xba1542681d) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1762744d88b) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1b235c69857)) (.fork (leaf 0xf21d432835) (leaf 0x105603262))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x1722d41c835)) (.fork (leaf 0x1622bc5382f) (leaf 0x14d8ea))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1be33c6584f)) (.fork (leaf 0x1ce1dc33863) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x2023f470881)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x19a2b44888d) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xb6565234)) (leaf 0x1722dc5a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 98 [97, 102, 34] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(inc h 1 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x17e2ec598ab)) (.fork (leaf 0xee17c2b847) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ca38c62865)) (.fork (leaf 0x19e2bc4788b) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xd219c32849) (leaf 0xf15db256))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x5d03a)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1ae33c638c3)) (.fork (leaf 0xbe15c2781f) (leaf 0x12581a))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1de39c5786f)) (.fork (leaf 0x17a2744d895) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1f23646b8d5)) (.fork (leaf 0xfe1dc2b837) (leaf 0x10960b414))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1a233c2884f)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x17e2ec5783f)) (.fork (leaf 0x1b61ec2e85b) (leaf 0x121812))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1ae2644b893) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1b635c698c3)) (.fork (leaf 0xe21bc3582f) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x13e25c0f817)) (.fork (leaf 0x1762bc5582b) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1a23344684d)) (.fork (leaf 0xda19422825) (leaf 0x128820))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x15226444809) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1de39c678c7)) (.fork (leaf 0x1762dc59893) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 93 [95, 89, 85] (by decide))⟩,⟨(up h 43 [47, 35, 59] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x17a2ec5689d)) (.fork (leaf 0xb215c2a819) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1d239c718c7)) (.fork (leaf 0x340580a012223846010) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1c2344668c9)) (.fork (leaf 0xf61ac3182b) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1322240c809)) (.fork (leaf 0x1622a453889) (leaf 0x1596ab292))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x19e3346584b)) (.fork (leaf 0xd619c31843) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x17e2844f88f) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1b634c6585b)) (.fork (leaf 0x2022043f841) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1ba3544e895)) (.fork (leaf 0x1e22c457831) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1aa324628c3)) (.fork (leaf 0xba16c2a81d) (leaf 0x123896))) (.fork (.fork (leaf 0xee0fc1b833) (leaf 0x1d239464869)) (.fork (leaf 0x17627c4e89b) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1aa3144a855)) (.fork (leaf 0x1021c434831) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xde1ac1782b)) (.fork (leaf 0x1622bc558a7) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1a233c4784f)) (.fork (leaf 0xd219c23827) (leaf 0xeadce252))) (.fork (.fork (leaf 0xc611421803) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1c22844e891) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1be36c6789f)) (.fork (leaf 0x19a2744688b) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xb4561234)) (leaf 0x17e2dc53837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 59] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 1 2 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1d239452865)) (.fork (leaf 0x12223c46889) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1a233c66891)) (.fork (leaf 0xf21a432829) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x640a813024043084)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1a232462889)) (.fork (leaf 0x10218428821) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1021e42c839) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x2023fc4087f)) (.fork (leaf 0x1822c4578ad) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1a631461883)) (.fork (leaf 0x1b61ec2d84b) (leaf 0x122894))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x1e23a473869)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1aa34c4a855)) (.fork (leaf 0x1de1bc3584f) (leaf 0x1308b0))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xda19416825)) (.fork (leaf 0x1da2f45682d) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1822844f899) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1c237c6d89f)) (.fork (leaf 0x15623c45883) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xba15422815) (leaf 0x1ee3cc738e3)) (.fork (leaf 0x17a2d452835) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,⟨(up h 90 [94, 82, 26] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xc21642a849) (leaf 0xc8589310))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x16a2644a893) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1ae354698c3)) (.fork (leaf 0x1da1b435865) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xbe13c0f80f)) (.fork (leaf 0x15e2b4558a3) (leaf 0x15ceb2294))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1da3346584d)) (.fork (leaf 0xca18c22825) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x17e27c4b81f) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x14622c41803) (leaf 0x11161b268))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1622bc568ab)) (.fork (leaf 0x16e2d459893) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ca334648c5)) (.fork (leaf 0xc217c2d81f) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1da3345686d)) (.fork (leaf 0x17627c4d893) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ae34c63857)) (.fork (leaf 0xfa1d42a835) (leaf 0x106605408))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xda19426845)) (.fork (leaf 0x15e2ac5388f) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1be33c6384f)) (.fork (leaf 0x1ce1dc37867) (leaf 0xeddd43a6))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x20238460881)) (.fork (leaf 0x15629c51883) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1e639c728e3)) (.fork (leaf 0x19a2b44680d) (leaf 0x11e635270))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xb8569236)) (leaf 0x1822e45a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 24 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(prev h 17 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(inc h 2 3 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x17e2f45d8b3)) (.fork (leaf 0xee15c29847) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1e639c718a3)) (.fork (leaf 0x15e27c4788b) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xe21a433865) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xca15426845) (leaf 0x5602c)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ce33c648c7)) (.fork (leaf 0xfe17c2d84f) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1de39c678af)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1c23646b8d5)) (.fork (leaf 0xf21dc33837) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xde1ac2784b)) (.fork (leaf 0x17e2bc4782f) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x17e2ec5789f)) (.fork (leaf 0xba16c2581b) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1aa2d44e895) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1e6354698c3)) (.fork (leaf 0xe21bc35867) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1762bc558a3) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ba3446684d)) (.fork (leaf 0xea1b432845) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1c23746a89d)) (.fork (leaf 0x15224444809) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x1da394668c5)) (.fork (leaf 0x1e62d459893) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 93 [94, 95, 89] (by decide))⟩,⟨(up h 43 [41, 35, 59] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 45 [46, 37, 13] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xb215c2a849) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x16228448889) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1e234467851)) (.fork (leaf 0xf61bc35863) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xb212423809) (leaf 0x18620c21803)) (.fork (leaf 0x1ce2bc53827) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1b633c668cb)) (.fork (leaf 0xd619431823) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x17e2844f897) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1be36c6985b)) (.fork (leaf 0x1021fc3d85f) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1de33c5788f)) (.fork (leaf 0x1e22c457891) (leaf 0x1776e75cc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xba16c2a84d) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1e23a472869)) (.fork (leaf 0x13e2744d893) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1ea35462895)) (.fork (leaf 0x1021c436831) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x620bc1682b)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x10811b) (leaf 0x1be3446784f)) (.fork (leaf 0xee1a433847) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x2023f4768dd)) (.fork (leaf 0x1422744c821) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1be36c6b89f)) (.fork (leaf 0x19a2444688b) (leaf 0x13783e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xb355f2bc)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 3 (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 0 7 (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1d2394628a5)) (.fork (leaf 0x10d18f) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1c2344678cd)) (.fork (leaf 0x1d21c434865) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x610a212422843084)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1b232463889)) (.fork (leaf 0x1021842c851) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1f23646b859)) (.fork (leaf 0x1021e43a859) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x2023e440879)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x2023045f8a1)) (.fork (leaf 0x1b61ec2d853) (leaf 0xcf597242))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1e636c69893)) (.fork (leaf 0xfe1bc3582f) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x14227c1081f)) (.fork (leaf 0x17a2c45688d) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x390360680ca18822024) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1c22844f89d) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x19623445883) (leaf 0x13683c))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x1d239c728e3)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1fa2f45689d)) (.fork (leaf 0xf21642b819) (leaf 0xc758730c))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x1d239c638a7)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1a233448851)) (.fork (leaf 0xda1ac3284d) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xda1341680d)) (.fork (leaf 0x1d22c454889) (leaf 0x15b6af55c))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1da374668cb)) (.fork (leaf 0xea19431845) (leaf 0x12789e))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x17e27c4b88f) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x20220430841) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xae15429813) (leaf 0x1de39c578a7)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ca31461845)) (.fork (leaf 0xc217c2d857) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1da394668ad)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1be35c69897)) (.fork (leaf 0xfa1d432855) (leaf 0x105e04406))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x20230440841)) (.fork (leaf 0x1de2fc588af) (leaf 0x1686c9590))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1de33c6584f)) (.fork (leaf 0x1ce19c31847) (leaf 0xed5d33a4))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x2023e470881)) (.fork (leaf 0x14e29451883) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1be33c4f85f)) (.fork (leaf 0x15a2744680d) (leaf 0x1388c0))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x11b806)) (leaf 0x1722dc54839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(prev h 17 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1762cc5589b)) (.fork (leaf 0x1ae17c2b847) (leaf 0x11d80a))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1da3a472865)) (.fork (leaf 0x15e27c4780f) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1d21a433865) (leaf 0xf1ddc3b6))) (.fork (.fork (leaf 0xce12423843) (leaf 0x6704e)) (.fork (leaf 0x16a2b4548a5) (leaf 0x15269d28e))))) (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1be17c2b81f) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x2023c4778e9)) (.fork (leaf 0x17a2844e895) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1b235c6a859)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x20238440861)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x17e2ec4f83f)) (.fork (leaf 0xf617c2d853) (leaf 0xcd593242))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1b635c69893)) (.fork (leaf 0xfe1bc35867) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x4207c0e81b)) (.fork (leaf 0x1da2b4558a5) (leaf 0x1606b9296))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1da3346284d)) (.fork (leaf 0x1ca1d432845) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ba3546685d)) (.fork (leaf 0x1922a444809) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x1a233c668cb)) (.fork (leaf 0x1e62dc598a3) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 93 [89, 85, 77] (by decide))⟩,⟨(up h 43 [47, 35, 107] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 18 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 45 [47, 41, 61] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x17a2ec5683d)) (.fork (leaf 0xc21642b849) (leaf 0x11f88e))) (.fork (.fork (leaf 0x7a0d419815) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1a625449883) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1a233464851)) (.fork (leaf 0xe21b435865) (leaf 0x12e82c))) (.fork (.fork (leaf 0xd212422809) (leaf 0x19222424809)) (.fork (leaf 0x1622a452889) (leaf 0x159eac556))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1b63346588b)) (.fork (leaf 0xda1a432863) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1be2fc5089f) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x2022043e841) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x14227c4e89b)) (.fork (leaf 0x1622b454831) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1aa334628c3)) (.fork (leaf 0xba16c2681d) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1762744d893) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x131832))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x1622bc1882f)) (.fork (leaf 0x17e2c4578a7) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x19e32c6384f)) (.fork (leaf 0x1ce1bc33863) (leaf 0x12a824))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x2023fc70881)) (.fork (leaf 0x1822844e821) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x15a2744888d) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xb5563234)) (leaf 0x1ee2dc4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 10] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 1 4 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1822f45d8b5)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x11e88c))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1ea3b472865)) (.fork (leaf 0x16224447889) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1c2344678c9)) (.fork (leaf 0x1d21a432849) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1d234464889)) (.fork (leaf 0xd619c32863) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1e638c698b3)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13e6754e8)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1b23544c859)) (.fork (leaf 0xfa1ec3585b) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1e22c4578ad) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x19631c61883)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xd159b244))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1f23a4738a9)) (.fork (leaf 0x13225c4a889) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ea3646a855)) (.fork (leaf 0xde19c2782f) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xea1941a825)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1a233c6584f)) (.fork (leaf 0x1ce1a433863) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1822844f891) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1c237c6b89f)) (.fork (leaf 0x19626c45883) (leaf 0x11762744c))) (.fork (.fork (leaf 0xea1742a815) (leaf 0xb155b2b4)) (.fork (leaf 0x1ea2f45a835) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(prev h 0 3 (by decide))⟩,⟨(up h 90 [94, 122, 26] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1822fc5d89f)) (.fork (leaf 0xf21642a849) (leaf 0x120890))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1aa2744a893) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1ae35469893)) (.fork (leaf 0xfa1b43582d) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xb613425843) (leaf 0x7a0d40e815)) (.fork (leaf 0x15e2b45588b) (leaf 0x15d6b3564))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1da344668c5)) (.fork (leaf 0x1ca19431825) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x17e27c4781f) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1ba36c6689d)) (.fork (leaf 0x14624c41803) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x17e2ec578ab)) (.fork (leaf 0x1762d4598a3) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x19e324638c3)) (.fork (leaf 0xc217c2b81f) (leaf 0x124898))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1e23bc738af)) (.fork (leaf 0x17627c4d88b) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1be35c63857)) (.fork (leaf 0x1ea1d432855) (leaf 0x106e0640a))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xbe15c27847)) (.fork (leaf 0x1de2bc5582f) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x19e31c4784f)) (.fork (leaf 0x1ce1dc33847) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xca15422843) (leaf 0x85)) (.fork (leaf 0x1c62cc51883) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ce394718a3)) (.fork (leaf 0x19e2444788b) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xb956b236)) (leaf 0x1f22e45a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 24 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(inc h 2 5 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x205219ec95503bd0cd6587833317020dfa199c383161d0cc63e68b12865f07ec2ce432d895209bc589432b937e19dc34c4329867a0cdc0ee432789a6136c045850b03c10c960bb829086471c843c543218856109c0f0431b8852162420d430f80122a0c5678aec85ef242c5e5890e85eb281450381de85e3246c48a81e285df2b4c58942ed93ae279458f42eb937226c458f42e98f2a2edc3c74133826204cc0f042e785222d9414642e3921a2c3a170c3bd0776077216fc389071e078216ecfd91fd1097612e8e0e85b7097470642cd84ba382a165c25d1c110b2612e8e06842f085c68f42c3842e347215fc2171a350ab610b8d188557085c68b4237846e3442154c2371a190a9e11b8d0a854708dc68442a1846e341a11cc23919d90a4e11c8cea850b08e467442838472339a140c23919c909fe0058cdc84fb0924643427b8492321213cc249190509de1248c8084eb0534630423b84763142139c23b189d08f611e8c4284b308f46204231986609641188c2484e30964610426f95a6224451f426d960a02ec245812284d70f0c0ee42698e361e4a133cb0f0aa20c7c1bd426590f629444514263824e2c12130ce271c52097e4498321161d097670180011c0900c65828123006204a20e5c1cb0ecd092e586836100a20da2123cc59014e316a11ccce103e2338a11bcd031a0a1c9a119ccef16ba33c210bcd1303ea345210ac679161508466668ccb16aa32820a7ccb5022e32da005c00b198e32d465b820d001608d41248cc7029e31dc6438c99001609240a68cc7029e33246568caf19423254642825d18e508366458b531919053e65b8cb518d22d2c635400b84be053c1248c89046a31ec1238c670476315c10a8211042e08cc11b820d00163f9c7f28be68017002c5fa420d841a300a11bc237181908ce1198c1a842f085c6154211842230ea10ac2391891053e1248235029a08ec11e8c9d193e322c6468c8718ee31e46348c6b18c63144621824b046208546118c25183e304c0a78c10849730cc6168c2f0232092a12fc249046a05346588cb31942096c64c8c8718f209766308c591686316a12dcca119162d44646425984b2303c0f48c1084b30854609424b8d6a2c12124cc7d03e631fa11ac14d048e31920a6c249049608d41188215186a30dc6178c23184a307c609814d1821092e11e8c44849308ec6294247848e08f411c8c46848f08ec62a423d987a000c61f423b989607bc6264239842208d461c4211842e084461442178466085c60c4233846e08cc6054237846e08e47f28fe317c908e60058bf2846f08346004235842208c46134211842e084460b42178466085c6044233846608d47f18fe117c508d60058bf0846708345ff42318422085460a4211842e08446034217842e08c47f08fdf17c108c60058bee842f08345fe42158422301410a82171fba3f6c5ee421780162faa10ac20d17f1084610882151fbe3f745ef421580162fb2108cbfb041b2c045fb400b95fa2fa2004c0091736002a102c0091732002a0fdc009172e002a0fcc009172a002a0fbc009171e002a003c00916ee002a002c005165e001a0fac005165a001a0f9c0051656001a001c0051652001a000c001164e000a0f8c001164a000a0f7c0011646000a0f4c0011642000a0f1cb0315fe2c6a0f0cb0115fa2c620efcaff16062c5a0eecafd16022c520e6c00b15f600220e4c00b15f200220e3c00b15ee00220e2c00b15e600220e0c00b15e200220dfcae7001506f6549800a8377228400341b5913e001a0d9c89b000d069e44b8006833b2254003419b90c6000a0ccc85f0005065e42d8002832b216400141938e66001a0c8c72f000d063e3968006831b1cac003418b8dfe000a0c4c663000d061e3308006830b18c4001417f8c52001a0b9c627000d0566312800682af188c00341558c3a001a0a9c61b000d05462eb8002829f174c001414d8ba2000a0a5c0070b9e00120a4c0070b9a001209fc0070b960012090c0070b92001208ec0070b8e001208ac0070b8a0012088c0030b860002086c0030b820002085c0030b7a0002083c0030b760002082c0030b720002080c0090b6e002a07ec0090b6a002a07cc0090b66002a07bc0090b5e002a07ac0090b56002a079c599001103c62b4800881df125c00440ed89260022075c335000903a6199800481cf0cc400240e5865e0012068c32d0009033e1958004819b0ca400240cb864e0012064c3250009031e1918004818b0bc400040c385de0002060c2ed000102fe175800081570b9c000409785be0022048c19d0009023e0cd8004811b0664002408b832e0012044c1910009021e0c78004810b062c002408382a60002040c0d1000901fe066800480fb032c002407b8192001203cc0c7000901de061800480eb03040024073817e0012038c091000101be044800080db0214002406981060012029c0810009014603f8004808701f4002403b80f6001201cc079000900d603b8004806301d4002402f80e60012016c031000100ae0178000805300b40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x2bb22e4caab162504960928b048247048c58242858d922c1213cc6cd160908f63618b04841b1b1c582404d902a2c2a025c04d00962c342fd8b0681b70a1406d8cd50422332c6668cd70db232dc65d8ca5047a322c10a8c8c81b7172413c8cb7196a083413c8cb50b92036c11e8ca7191e09dc2d2824704e609642d98271183a2cd460f420d99423294106823c81b7322c06d8c8c8bbb3b4423f8ed283a307445834355869a0d540ee45db96261f322ecc0e301c207722ebcb0505aa018409145d59ab21e846ad43f187660c841f845d3894e0772094c129160917460f488a90c16178a134c79904d1173e174818d0f3a078a1bfcb0f06f60dfc188806903c117365888b890a5916ce2d98c3084f309e465f43e187c23eba2e5c3e11f59172613c8cc0848f091c62e45a58b4a31b22e3c1a9035609aa27cc299052e2c340f0830309f20da22e2c0bb05aa0a1a2e1c8d5161917061298b5f04ad16fe73e83911cfd166e0f783bd0b3516f66d687f51b5d16ee768898f1da516e601881e08b6f2c341b080cf06c516d63d4822503c600140f0455b9bd208dc6f343a19b7636f46d68daf1b422dd46cc43819cfa247473f436586ca2c3219ac55b15122c3a13fcb0d06d22ccc1b2427b864209d61d9846707dd096e587833909120cd2124c3070afa134a11cc0bb0b1a0a1a11bcb0b109508d6392878a84670e04587421783d2178a0a7c9451282077a0a6c429084a2c72089ce7d074239fa005c2330b6a085c11b823b1a0208e413d82750016053411a824919ba332c66f8c8b04b6044c6468ccd0d12316a089cc6118f2053c6468c8b199a332c6348c6b02261a94582414f990e31cc6428c9b195a053c661427584ea325413f8211195109ee13f821104f632b4662800b19bd16d60d68d2c8467350c6a085b51a5e08cc69845b5847633f415482c3052706b4695423b852616d413c8cc5047609ec65745b599b609e465f8cb5196e33646668b57199509e611d8cab1952096c11ec231192108ee1188275192d08c613c85b50b6e08ec11e85b3046116de1238c5e8b6b169463745b38b662c14617860f185916ce616806b185d16c66fa80071bed16be71a80051c6d16b672185ad1c860d1c72245ad961a16b472183531c8916b658788ab1c8916ae2d58b051e1a123c78545ab9e16103c78645a99f02126c7c145a79f9208147e5427d9fa200247e9427b84ea326c13e85a5046a31da13ac27b0b4e091c13a45a78b4a31ca0d6cd21035a348458587451a4506b65838d23035a2c42193c49f064d169663480bd18d5168e6658ccd0dda1b9c0f1459d9cee3a2c7468e7d1cfe39c45c58e668b37027404945998bd21a622cbc1e30b2b07cc0f04593894a0bfc26e4591961a26fc58685f5115a234a2c2c317069a0bca2c1cb13128614ea2bfc5ef0ecd15de48f85768af7298c52445179ec2145c7b145779246078a2b7c6670cd2077a1d7c3af123a2c322b6c78f031a05fc0f1418d8f1606343c7456b87620e9c0f045698b1a158c2b3c4c30acb02cc0f0456382f61312135c3c104d51586040807d04a10cd658782df03c2017419a40cb882e032c20e455d8ec22c1a2abc06306f515363a28b0a8a972c1436381870a871b4c0f144f9961a0a5414b829b03c20e8c27c8b1c8a7f08a411581dc8a672c341b4824b09b6134c07485328a772aec4fd8aaa8a67022c0f0452381920782288c5310a7a2c72280cb4504a913f614b816904ad13ee0c0828689f32c3429883a506d113d6115809289e314e425284d289d7142c28681e089cf14cc29f8b1c89c72c3c1c083851676103c58244e1925e24dc0f14187960a1b1c0c386c2899b0b7c1b144c5852e0a3a261c287051a021c260c29903c112f637486eb163d12ee5298a4f149a29440f186e30dca2c7a25ccf6114aa3d8a25bc251167e095224dc53b162112660b583b8892f27644f48b1e80d701ac3098b0e892b18fc34c433d92ae0cf2249cb0b0fa500de45681de804f00dc583802708f912462068a4889073ec42c78fb288fb2c2c415847c824f112c7734027804e009401d848302562c145a38126870715441c14483806e2c1c2418b0b105611f2246cb0b0f99120e2428b0488ff26644ca81e288fb2c2c39e866b108e205223dc87308ef15f41f343f987f22c32238c2f111a911b61bf8b0e88d3357c6ba44659b5a0a746d744638daa1b5c206445993d626ba1c1c31f070d04ae0958b04833722445438382832f2c340cb819b11a5114628e8b1c889f290c5e58a4683f33e540fc8f96885b3b442168ed2888f3d847b18a6314ca078a096c12d160911165828b47024d10fe7528eb888773c640fb8f1a885f3ed42174433961e15641bf43df87be3efa217c3df1f7910465278a4d163d103e4fb848d161d10365678ac9163d102620486c888172c1c3b8877b0ec110265d186ca880f2b3c4268aec83232c1c3b081910ebd10165208bdb14890ff61f58b7d07d90fe60f182f1114a21a446b43f78e7a20f43cd879287eb1e6c3cf8b1e87e73d842878f6287c33ea42bf8faa87bf3ee40fd8fba879b2c1430683cc87b71f543e981de878f254c1e343cd960a211c33586c286ef26fc1bb43c792a2077a1dfcb070ebe2eec3ae43b989ae2df426c4383961e24245e7890686f320ac195437793aa0dd61d9845e86bb0bd4137435b908e) (ReplayFast.packedGroup 6 0x77429f81a08df708dc05e823c81330f0c06e80988343058c0d0849c8df30d8c5bd83668def0a64059828a8deb1914368869c8de727f44ff81de8ba721c4317420f93fa174a104c209041e0c82378c1dd0a7e056a377ca5114a6078a370c30709a6136c045827a8dbf2c1c101804703a51b761478b4d0521174e43a857e85af12942e942cf859e0b5c58e46db85f6189a262cb0d00821312366c2ff0c4d1b2e0ff820306411b26583854502de073e0e78b6703a11b1e0ff820303c11b1605283e6898b2c34183854506c1026605c809909891b0e1ab835903b91b065008a0303bd1afe500888b0c5d1af623a89c116191aee2168ede8d7314dc19d852c8ca33cf47ab464d9e7a3d42165cf2d1e020b2a325ced71dd519261648ec68c8f3ab476346439d5a3b02320ce831d3118f61308e6c8c77395c73645ad9cae39ca2adc55b0b5916d66d98dc68b6736cc6e645b19b1236722d7cd891b450a861508d74806700cc6a845ab9a6a35422d4c0331a95169e69a8d4a8b4b16947b286511e9d16962d286511ea516962d385a50c9a3cba2d3c5ab1e7d16962cb82cb0c963c0a2cbc5850c923bb22c2c5230c8e3b62291c2c90c863b0a164c2c90c823aba164c2a30c7a3a6a151c2730b623a12139c2610b5e39ba130c26104e60a8c1648e1884c3098472c427389ea09cc31d8dde89eb0f842d98dc887c30ca42d48db486530aac2d38d9e85570aac2d28d8a85570a842c28d76854306b41558d60835b00cc1508d4c80670a040d68d36801b003c00681e900c60ca401943b18762248449483a70b2d0aa63d1821d0b6908c611882a884b308c465d82590a46334a140c231050213d465e41f983f20f8232ec1f90cb9196632c865c8d6f3d7c7b846b59eba3dc2355cf5f1edd1aa67ae8f6e8d4b3cd47a546a39e6a3d2234acef705b51a4e7678ee48d233b34772468f9d9e3b8a346cecd1dc51a2e7528eba8d1339e474746859cf63a3a33ece7b1d2119e615f8e6284bb374c12e46699baa0972333cdab1b7d19966d48dbe8cc736ac6e046619b023652005c00b1ad90b0e0058d6a855332ec1404231855208c464942a9991e329a13ecfc104f90a4e7e08fc481b7036c6aa427181b6354a005c0db0016355a11dc2711a71036e330829305860aa406d823b19fd19861388d3e8cbf09c469d427d9f8609f21efcfb707bd0f867d383e08cbb3e941f045cb9f46172a32dcfa10b9507e67bf81f88cb33df40fc448f9ef6123a32bcf79091d103e7bb840e8ca73dd420746519e7616ae3268f2a85b73c2416d42cd9e0e0b3221dcf05087616ac789443b88763c82326c64b0c9a3bfc2d58f0e8c9b10ec78e464b9dd2192676a86479d7e190e75586419d2e18f674085b19cd616be1308e54857f388c15f42ad9c3e0ab2153ce1b054d16b670b82a284c30b242d685af1c2a098471545af8b5e38e22d6c5ad1c8d09766f2825c8507378c14142779bc209da2adcddd04e50b2631d82c90b62376c2ad8dea8b6316c46fc463b9b8a16ce6d885a99b36169e6c385a59ae616166ae82ab9a920a860d68d328503334412c41ad8a4606b415582a119e6333c14041ad835a3492291ccb909eb323c6514247983e091a16ecc1d048d09f616e827d0b4e3f3a13ec27d1fad0b7616e84f50b4e3f3227ac27d1fa907e60fc8f930b523e220fcc1f91f39123e2478f910b523e1a247c1f91f35103e2078f8f0b523e12207c1f91f310b6e16d85ab1e2d0b6e21d8f24859b0b342d58f14859b10ec79142cb859616ac78842cb88763c7a15fc2bf0596098471942cb8b5e390215fc5ad1c9d0ab615682bf04c238c215fc5af1c7d0ab62d68e4c854f0a9c15682611c5d0ab62d78e3c854f16b472542a385460a9c1308e2c854f16bc71d42a38b5a392212ec25d0546156c6f942a38b623802141c2db0506156c6f842838b6237fa13bc2cd04ee156c6f742778b6237f2139c2cb04e6156c6f642738b6237ea138c271057e036c67c82a684e306b4694425984b20ab4151828319e909660d68d26848f09dc2d2824704e6096413885b286d33e2c19a8f8c85e7103c2478b0483df000458683690496148c17940b583de02d427a415b83e206bc0be815a8af7221c2bd457f800222c444688668a0300042c240d5960e1e742bf409383de035405a809289fb0a5c0b4850109f914ee0f780b9012513160f784f48933143424c44bd8a762c4a25dc177098912565268a4f097a12ea203c66f0929066e0cd8b0e865b127c19640098012101a132c00504c918e666686d9199518de20e8b83083d07562108b490835067e34d8bab0d4105e60fa850d02f207fc0b5819e83a72c1c0e98b5903a918d64298009151a27d45764445888a04aa319c8151615034e0f980d28c631d9c583462f8002219a316c005114518ae4838b0e8c5307cc332430f93d20c3a313c00105e51896001862a8c47236c586462191b22c3217bc2f7161d187e4848b0e8c3b242c587449d83e2056a0fbc1f70939186e0f7809286c30d84586461983d200ca1afc35f1619185e0fa819e83b3076458341cf839e2c1a30ac1d5160d075e0eb8b068a5b14b458842e5800e0b921bec37d161d184e1b48b0c86cf0d9c586436386c62c32308c765160d17ee4688b0c8be7234c5864205840a2ba22f1c8d716190e161c28b0e8bc30dec58745df8012))) (q (ReplayFast.packedGroup 6 0xebe73e8b8b1cfd0e7e1d7839f161d192e32582ca90d32c2c0268237178a0a3201bc8af006d219e79c8f4090cb01fc128456181ce15840f04863960a27ac11e486193d60d4e4dd89ae83b32c1c0ec8b3703ad0d1e1a98347161e22ac586407b849e01ec12a47ad9b4236da2cec59d0f591cde099873689830a5c260485f9296253c0ef485d807e0d8242dcb0b07b50c9e2be8305064d21664fd86ef148d215e587823316fe11b2204c40916091b3618b83b50d99215656984bc8e7f182c39f88518bd2085a2e8c73f0ba1213e4df85f50d3513ee2c684fa86b70d6c58544519ec23d8c28b845086cb2c341b28b7906c52136586853709991be637c85371619212e05b861a9043147c0f08a63104121163f68f4490872de41f546b98ab21ae241fc123169e049241dc0e503c120d6067839903c120ce03384328df31be4586482f84be0c7c414ca49176e290a37cc6f9008a13e2266cb0d06761332412c167049d208600181e28a672c341838532903f223c317481d9402206a147c28f168e0a2a40dc8ad0ba5088e2a6852c843f087c111814c902708dc420881290332a1c13748178e7a0d6a40ac1df05ea223c456862e902702ec14343798bea0de2408c05300761852286c0bb024905ae0b5850d09b9202e1f583ef013a0bec0ee480981460faa03ac26300ea048a402ce67161e3a1c74483811ca618ea112cb05026202c4094421d9ab2356c10e822503c1200e24588018176105a2a1c6d10a851ffe58683070a6e0d82106cb0d0602184a09bc60d041904d609a813716391ff61da831d0db51fee29b824884870c0c26842418486090426947f98cfe1d0c30486fc87cb02941f2857d171a0f9a1adc68306b51fde0fa81e286eb2e241ba47f59392274c58f47f386121dfc31746958f0e1a52165c78d0f0e0b2a329c2dd0ca510ee3c3843a8cbf0da432f455b8a12156a130c3690a12091c1308e72854f142415343e186d2091c1f08dcc855b142415646798a1219e2138c36904e108ee1b4823a8067091c1b4803281b70da406d42c9848e14241b482c91d8109ce1b48509048e09ca31ec24706d2142431e432986d2091c1944523848e14241b485228547091c1b4850905463a622d4c24706d216a227ac369048e13d23f8c24706d20f846e342a186d2091c15041ad86d2091c0d6428186d2091c140421186d2091c10842ab86d2091c1558da28cc3002c330464986d2142412386488cb30b7432c41f985ba07e232ec2dd0cb9123e16e848e8caf0b7432b46a58f1a1a92351c78d0d450b363c382cc85b71e1c77c82da8fdf1e3479847ed8f1a3cca337c66f0ce6077a3f5c9d304091f9e0c0849c8fcb0774135831d082d010e0e8804303ad1f8e183846707660f9a3f0c4651b751f7e58281210c02152a3e5cb0701aa17bc3ce87ca8fbb078c377888714891f6e4e882048fb3223439c47d7928e25240ef47d1960a036409447cf960e18c43e5cbb50ab90ff61d9832107f90ec673e83b11cfd1f26587860d150e18aa3e3c431086e2c723e2c33f068a07721f2c0a50afa0f923e0cb130f991efe66686d919950966754842d04b11ef62c6818305111eee1238369035a11a42ea47b986c61ede1c5838d16391ed645987b393c626ba3d8cb110a82069429647af813e0a6412b47418afa1d023d6ce69161e3a2c74687a78b7e1e96738879b9ca2396a1bac46b06e91e567438e890b7e394431d46b785ba3d6c3af86b70cba195c3c2c3df0cb610bc3c2477f914a22a40ef42c389020ecc20b400b86d20b0c3ca8d450f261dfc005479584e2002a3c9c2071a5d1e365888f2709523ca21b4ccef02e233c216ec3691621091e3c682470bee0b723c6cb070f1a091c2fc82dc8f1b2c3416e804f048d1e1e77e84751df51e167e3827c8eff08ec06d477d8baa34c23aacb07007a14e40b781d080b3016401386188d031d5438981e0862b1a04303821683ab0c5421381d48daf21a4441862e8dab1b5436b8b1e8c072c140f186030a95015e01380570c311db64488a4a8ecf0bfc18c47658b8606cc2f943198632189a23ac9d508ea2c323b1c0410c311886310862281370e5c0f040938136024a3b0c79903c51d7e7b58f6d07e63d347aa475d90d618ba3a0c0a50e8115c62b8832e84b33ac4118cec51db50846118821104b11d6e74387599cb639c23aac0a108560ff2103cd59040e356a21cced108723b4a3a9c1e903b91d467a08f548e9f2c1405d81228e9b35643d48d5a8e8b36146c6474182de093a39dc16f09b11ce6437862e86a30d441a581dc8e6f02bc069461d961e18745e482e28e6b35643d18d5a8a1338441848e128a0f1424283462197421882399c60d16091cc67648ede8e5f11040f045078a0e2c72396cd8d1b41066e306819a8bcf179c10b472b84f22eb41064285960a1b4432782848e532c342fa8a770be51c8e2c681830b89037606e80df03b91c7e4da89c308211c7643b857e8e332c342a0804906c11c5e1458b6105191c560ef8707042d1c4e182842707dd1c3e3ea86ff0dfa0f6a386cb070a8205bc38681ab03a11c36583854102de0bf438281d08e1717ac10b4709852e05dc36e47078e921d1c0ef470583520772381c4950dde17bc0cf4701817a02ec11e456d8c5618740ce856c8dff1d0c3a081de881b0ba43cf879b08191bf62f682168343) (q (ReplayFast.packedGroup 6 0x3a724e3c9991af9270e4cc8d789383235c75049bd8c26092c07484c093670aec10081d6935b27342fc86988c332244524405580aa186249fc71b14a624fa4d5c1dd0bb2010400649a9815e04920b2c1650939269e02080e300191e16020890e8e3305d424e46fb960a19ac4f882850c050a8e586846f0e3109ce4cc88d712ba09cc32083a105450766241865d0f090236583816903b2023412a456382f60a5c2b186fb051516ce2d9827693471c9c3c5499d96261f0a482c1671209266e58289eb026d15b60c3856c82bb057424e435f961a15141af483382de24121d0ce67075e39a215ccda70741082e4198b0e84130824105814c856b0ae415a81e0933335bc11647e19b3236943f0498b808e0d8a426cb0b009a21344c544d789b62d7c26b4997828604924cac4c10b81264e17e85d8931f1764582498b908e2c124c4c047071e0d924c3c0470999260e39388cc93031214582497d908a3d624bdc8b11166077a42ec04f06c12136409804c88e711cc42e470583561c122fbc5b50ab5011658681e1008a2132027c5f7009e2c1a4bcc33b0f6e2c742a483848113022404886dc8f5f0c1c309473f83c20b7c022836a8ceb19d4459873e836b107c5a68420833b06740da88288f5b36142328d8d0f5906ee0b787ae834f069c0dd88288f5f0b043d749779712117a1f2c47307c9250633b89408c5f077c42f862e92eb0f144a6846708bd056e0b3815a92e72c3c2ac834f0bc125c64ae8b05196a1efc0d6496589820a42140c28112bb322c10a8c8c91ff363c6d088fe92af18344f8891292a7113c73a473b8a721cea4a7c849150a177a20bc1dd0172105a4a4c2df05621eda4a2c16d04a10a0614082110f7e32da4a0c82b009924fe5228bcd148d24de0a083a903ed0f9618383e48fef1a7c34e8877009e0b140e84435886a26743fb48018b1a2002498c6750e1524be18f858d100524b658587c28ad739f42b58e7e925702ec20c492784ee36dc6e548b79cfa22dc73f43b5876a0772492c1750515106620b8b8d0831096612c887a923f0c840ea841d016207822c2c16509a501f61f3807d07dd10ee3f6843b06d2142412385851de109de3f68276857f1fb415f455b8fda156a141c7ed050519a63f6866884bb1fb412e42738fda09ca31ec7ed0c790a8e3f682a29237114c22b84168dab2abc36a48618cda218248ac66d137e26ba3fbc7f703c124461868626921f038c03086188adb2c3c4f5856c921b2c4424f890b8a7214b2282c1830a0924264e685f50d31167673b859c920f16ec75e47459b760e842de8744920b15f412744a989522c42481c60711a922563028894831b1834423818c920339f44948e7e91ff11946db48fd9166182c31548fb947e2f5c52048f99ece3da425c8f390c9920867b08f6314ca208204dce7d1cfe044c04d48f78c622e8430848f58c0a1e743c748f384aa094416280a70d3123c604584da847b195411e4737813e1cda477c29b052a2c72476c0af00ed23ae14b817b051d08ce5878385167608ca473ce7d09c239fa472cb0f0abe019c2f048e191862e7437a48db8176121420b46e98dc61ba422347ed9bb20b146eb40db8fda036c46c8d4e81b7036c6b348d99ab2356c5b78d4491af3a541e28e9290433d844108f6291ab19cc38544ad845212b43f348d3814a0b0412788d196e20932466c3350aa2291a33dcb0d0a6e0bf41b045e7915e179a03fc67b0cfe077a03ccb0f00ce12242f0407383c21304051807900fe01cc06948c9960a121401848c5961a119c183824a8c1f21bc0a7862e80d7183c0358b048ccf085c38586668e532c34438872891871914368869e84af09545a28256842707d42a1420b8416084c19048399b5a0ad46d743ed87da2d141f74667809e2c32331c6670cc636b46d78da516ea36623dcc9b7128626ba0c4c69b03121a6200bc011002e09ac18b8481082d1a9673e8e7f0b7e24d458646a3961a14443dc45b9960a09ac24280cb0b711a5634a86a485b70b6c35242a785b61a8a13bc277054d09c61388d668fdb036c6b446a58fda1a922cbc7ed1e8d0b2e21d8ed71de10afe1658509048e0da42cb42ad855a142415f8e648fdf0ab4730444f855a397a21dc43b0fdd0b3677a82cc839717dc0e542c5858a20e4583437b889e2c3c5238a431516097c1bd46cd86aa077416b86cc8ecf0d2c1dd87668d731ae458846c58afa1b123efc11d0fbd1f6645287d88ffb120419c845e8e3b27f438e447b90de11ea35fc9510d7d0c661a6831889570d0425587fc916f24842b589290fed20764aa881c8ba317b42e848218a422082280c4a5076a0bfc280420f9282083a2d5c65f0b5504a658280af025122ae56985c8914712ac25681dc914321f4586431989560c6244fcef305992276306878a9137019430c48998bea17dc1b048978eca078a44ac79d0f2104ae5828129167204aa449c6950d4522167298e5a87370e6c1cf8b1c825b06b41508469040e351203bcb0502522cec096407380e601dc129487f9db621ee3f78eef087521e641583aa810304f436c8b0480ff01f4040825280f301e403f825290ef1a745ce869e8ec31e743b047378042007c00c84c10e6d21d66668ccb027a1efc582486580f22192439cac304090eae0268bc4873f39f41cf8e7e873739fc73e839b075621ae58783811619) (ReplayFast.packedGroup 6 0x1b0a22cc68308b10b3676d82cc94db27e4166456d961e2c1442389eb0ad9206e4238a8c8bcf1c1c2f346f38fde39d2302ca6d11cd17ee30282e2846b21043a48607046906a6379881b03bd058e0d4816289c313842fd43d39cd22c3c72e8a951ce239442df8a3685472c341a182a287930f241e9841c8c332b4c30c4abf96161f0a55ec71b14812ae616a80bb090a27521d3ce53161a28dc4e78e7d1cfe0e9c31d4ab382e6078a556c06b0f212aa610885a6954f39d4552ce8b13652a8e7a18f551eda195c0fc829304fa288c32983f31ecd2a867288a948f4b1e9451b4a998b2a3daa0ecc9c303b129666c28d8d0b5e296254bcecb1dbd04ae24280bb0255175e2ec85d6844335641108d5a952b16b451b89cf070239a431d442f9ece10ba1d4cd85065211942fb43a391de0ea41d1494992920abc3db4a31804202bc26149d1851e0a2c05e83cc85530aa46ac49c79ec229547b146699ab212b46ad460f915a044430742ad8cd20ab212ec25d055919e633486789383097433c429387be0a4a345c9c10d15270e4e08eb69367270475a427184e2271a06dc0db138d0a0e6e88282931335944e1497992f22c3a498c46b146102de05b8b0492072624586447388e62c3247ec9b3160d1fe63a489028fe723f458747f1885616341d9848101660c7c21143278042007419340d7821a04443f9400d81ae00323b3c8af1261072e0b881ca894312843b3478d91521fe209acb05026a1f42320c78d1ec5098e02e814304c50c2e31d86411d65068e1858626816b0d140d140a9813a02d204ac0a901291e164e888728ab71fc42ad41a383461e12549c51b0a320782548c0a301a52a064188823082128be5178f6094b7296c7b149a9960a02044d445df95b2177a47fcdb70b65214e54088fe90271c9c409415982b2067a1d1c3a309811f7e260825282432c1409087de87c30014260427787c209da314c64f0c511ea642987a8951f11a42d74a8d8c0e1e2a545c657085d08c611882cc9513075c5988614939f3a244e74a8194d636da53ec3b314f7119c22f456f8a8615bc34f45cb999a050c665442f83f2194c1ef85cb052610bc13e4147999605160a2814694db07d404d4a35946a2c12535c5bd1b3116d62da855a8b2b3d847b184470a42147c2ca4a698b4618f241fc83f16090d7e023835e910f29444438a4886db0db45054a678b2e3d62490c04f0d310e9e49083a70ab6285c2daca270b6924067298b0d161e39a42df89e88cb739f473f89010cb5297e44687c882af055c34c4805939e0ebc4024a5d9ce228da52cc4651b6d295e0fa81e09487373c1414a3d81460fc22b1c8eb0ac528ee6b189c2882f09ac20b4a3987120832154c2a91ab528de74389ce946b0b5413643a3874623ba519c5a708d128c605283f085132dc414445c5845205f42e24a2f94123d8a425c5d91095094e1288b5904a528ae2348d8e945305dc28d8616913b211c44e4a2788d216c2512c3b312670c8421046a59cfa39fc3528933163d10d67688ed3087210d2511c5cb085d267e72e8e70886b267c21a49a393460a2a50fc5b10bed286e74389cf1d610e5e73e83971cfd1e563ca89ce92df19144cf896e94332c3c18883890665285e6ac8d5b043a07cc2564a13808207422b2ceb11e823b1443f44218842107418885648d27372c13b4095812a186a0eccec90d261aec449889f0d5221147ac8f6b0cae07620a3c1471639282e5058b0c80a32c1c101805103a5283e18b8626941b097c199475b8eb6273a505c613166e0d9a27ac4f50ab502de07080b70245282628f852103c1280e05d88ef05a20a22409c2371082204c5b880bb051127fe3258f4293f33acc762842d1db527de3048216801b00fc006483f817620fa2f3c5fd0bcd18f631e82730c8227ce2df8e5093d318ec320486f90de207a4efcb0d08de0d824eec83f16090bae17584968bbf21242ef49db96161f32441c7090acd1d7605781e08c032b242e4449d82ce12722f7c5ef0da6067a2e7c8830eb909a613481e30c02173a4ecca630c5925766a2895c82af055c34e49d58196130a3adce69161e2c3472985bf0eb525762d4895c9333182c10b430d861a07824aec4690efa04b23cace69161e397473887948f5327cc2ef46038242180a24bc497135d05760ba815c8f47163c25e44ad8f461ea40f1416382c612b247ccb05108e1bea046c2c51056023215acdad056a36ba3efc5430fbe18045d6827882e705540b9878e91af05ec30b47ed90ee1a7c2fc81d080ab009c02a47bb8c7a19023c6ca5b14c22c7a3c3ceb31d891ade53181e28cb724840f145a5885a192a284c60b0ccd120e7a68f5511f110ee32d842e825b26644ae812c881f235c4cc895d08750afe46b895d13320afa1b4c4830d6d0b764cc895d0f75091e46b899912ba1fb416e83690f1a1e1c28482470b4a103a320c8d70c8109864cc895d0fda09821f0c95d13320f82345c8d70d1510fe46b843e8067257401942c991ae25744cc87ed059118f64ae89990c790ca64ae89990651148e46b899912ba1fb429145a992ba16a227ac95d133213d23f8c95d13321fc2150c95d13320a820d6c95d035908464ae821088d3266423442ab93322574155466193321982005c999001636046cb464991ae26644ae87ed0c910f7e24183de885f120c21749cf91ae)))) (q (q (ReplayFast.packedGroup 6 0x85433b845e9517028c21583ea8f972c1c415873d0f95219e582848b02491ebe58685370f5d0da67cf859710aa219c1b44267961e12041334a8985be088c52cc0a304a5138e58782f309c62cf41994a33833e1a8434d80a708ea0f9a4e5c74b161526a66a28b071a5e1754519435f961a0e3c1af481f90e2207a4c9ca8712ad021626081e1096e02141474987950e23ea329cb0b0f85194651188350ca22bb43294985814e02941bc49619dba21ea4a4c891161d24860c48760923b00ec0178124875b017c21943a5858a20ac04e870500850e8e14b829907460e941d681e0921f2c342a080190036261a1c9c39311dd140e281828e92170bd40ef833d0afd23c636f81e0902b253440a42b782ee0ada3d8c55906761ec2470c74b0a59161629c858491af2c341f38361014e2482450c55912150a7e04d829f073521ce15d825490a7154c3d8484382de13c2234ca7508d120d67a68f431eaa120c7b68a8a905b229c3dc480f90860fa23a2cd8d0fc2369c3a247ad8e4e1c941434797803e00640588321083904c621580b10262034a3c2c06b0c1a099a353cb070a7205bc36381a50d4d1da627581e10982235a155c2810cbe353c51d8d8f0556214c1a5431d863a20023aac91d05c51bc62ec80a88d7317d453b87688d6302643104277865209da2adcd990ab519063208f608d5f27c432789848d4f2a24583466583ba1b0c4874407939a101a31fc49f09d61cea310c2d71525186e7288acc86fb2c3c1be8b870665174e44685d28bdf027430d421d843a2c1c2ea45b3961a119c3ff459d845a1f0c129454d960e0b043aa453b928612144bb42c99b0a366423282c888d326e4439434b8502197c6a78a3b0b4e11a452c8d85065211942d9425b8032006c00e825a81df2c3453b88a080ff11f4582806700fe03bc1a58a3502b61762077c4a501dd076e15d81da8a6b00dc48a45058c7e2422270c167096d132e4808642898f23c4269434b87820d2a0f3c38903cd118e21f868c87c3278c4bd89ae87a729d43c2439782e20942111c389071e088a1c3c4c1073223ba15bc1a50d8e07f2159c82d1395088e159894883cf0c441c24113946e0f4c1cb8113056a17da0f2c7210f2d076639388fa817f097c448807880ff0d3c23e807f017e03be5828067094e176451a40b78902019c05d82d50bb204ba055cb130f8501fe240807f15d62c140338a3505aa02dc05d81251056085458984930156056c4c940c7960a26a456c40ab960a038c2ac8067070e0b541848b0d121227342fa863f0d360adc4d481430156078437885d880ff01fc2a686b90ab201fc2d0859f16261f4c3a187d7101e088c5de87c3045a12045868af30a5e132c2638afb052e0a64477883510ae0e1402f80c703c101fe183807e819f1634282407f8bb6366458987c31b0a19842328665045a12047cf8559161a39440ad80cf161a2c4c3e9894700fe07645868b130fa61f5c3c681e9078a24f43e1815b045a176c2408559013216840ee80ab05f217841c281b500be03bc26081e7098e14d20ecc82b12b62422067caf31cd2033c58987c302b608b42ed84810ab202640ec805f00ca077417c84c11602079a0ecc15b0ab20e1c2f080ab01ba06bc0ee852d00b2132c2638afe819f3284415866b0f7e2be44e685f5050217bc484819f11c23dcc485865f088e370c5778d2f01b6270435886af0d4e2b946c88cb50fc21eb416e8a430d2616c42278e5b0bee39d42ce8a950cfa1a2c0ec805f019e17d424d84cb098e06441f08afa819f14b40f286dd019e13020ecc0a7161a17d44e6830904ce215c2f08f4d04be02ac2708a770c4229e45388f39036206bc231826b0a76117477381d91d7a25844c243e187c2150a270cb0d03221382580c4cb098e12da57fc4c1096d079e29681e703ca1b720adc22902b5141618f85049527077429f815a856f2c3403c8a930efe0ada57ec97b10c12bee25b8251014e242257cc23715dd2bc602f846c9397272c5784af58d06279c57a4af78bb2117a57ac0370f712bce3c687d907b52156589893d10a92bc655b820495df20ac335863295db0fcc7b3490b834a242a0d7c1b1035d188624d852c856f188458642b3856e0acc0f04aeb960a019c16a8ae08de3057c37848779ee6195a381c703092a191443b4ae980ca215a573c0d109812b962d58a3b0ba9033e06380cf07092b8e17a881e870f031c067838691db2c1409888ec95b70a5c56d4ae1960a122c41f4a5b94b63d8256fc05f15bb0e3c42b41af835e077256dc16d096d2a4e033848900f224741c345358a6a14bc26588ef096d1f6650287d8850736dc1414147999a332c0a188751526051a553c44f154d17c62f886d30d352b660a181e0866b0cd458849f7809627da2dece8b0d150ea62fb85bd0751169616485a495af0e0472940078d4a001c1cd48a1914217ca46ec87d11b917ee2fd8b0e95a3097c5224a0f80d61d9a1a5c34b141d2b365878e67070227a2564c09b03e6239a563cb0f1cd216fc52e4ac5890a0dd204ac09503b92b0e24280d912ed218e65b82728e671ccc4314a6b8a7205bc2be84dc85270a4c13e45fb85e217ea0a3c1471999066e58789f103351f26587889113e21f2213bc5b314d609da11ec8470e8e1c1c03f823c9583182c46a48db84be224446d4121823a0482546c3571096) (q (ReplayFast.packedGroup 6 0x1b0a009c0150026212a10bc5e5042d21e6585867710f12d7e17a8b12963f333466588750dce22da277c4ef163d2d367348b0f0cfa1a244f9844e963f13dc2f047c7844e1f1a1cac39507251b3e30686ce8ff322bc3fc40c9961e01e41a7848900ce0324219498d96160f6a1a6cb0f062e0d342f049219a8a17545ab46af8e8a290a267c9210ab9132626484cf13bd153e4c686ae8a8f151c2a78b1c92670bcc4f589dc83b30c84499858f03b1203e190880f03c10d2e1a585b088432c9458841d9884206d45a6825f062207644b24831904620c458f4b5d80d611b2248c41109212d6e0a5813f095926a6447862e8e5f26a439747f3960e17a43e74685961e224454387f2878b25341e2892e8cfb19f434283a11ce904de09b8b04932722444c94b5980ce15642f045a78502169a367c9f10d9d24e658885410a590d4e49c835294af21d42e58a570b45297e52f8b0e96af353c51d44b189623d821a0c3410c4d205e40b8b0a96ab15f456d4349961a0d242394af3961e00840118af293471c5c4d14b53961a11bc33d4b518e7a1d2c4868b06969f229c22c4b4b835624325a4c2270f422c1a440c2d1026921b6440886d0c5d10f66d28dba81a704ec21e80d2943f2a541a58a1e94bb2c3c733838114b92d1e0a281f696130ecc5844b458902079a579c48115e526e66c2846509e9180e08a8602936326e44d883f48fd720c43f54603823a180a5a1c8b315d92d0608683da8e67240c499440594a61c6c202423d960a279c4238b0f0f921ccc30688b31162195411e89fd03bd0c5645783148407175458341a79112069c0ce826483fb017c10181fc967f2c3427e8541121e28e40f04b3d93f6221a577c1df006e2bba59dc7110d7118a6322862896732c4c3e94b37908e0482395c72b16092cd61808a0a9667163c5244325852e0c92598c389071e01ca512c48114492bce587833915e515b6587860d0ad9265e502888d01ad016e582805b132d2cbe27d87e48e270c1c13a42f987661c4a0d1c2f9034518a6368898d0c511fde3fb87ed16192ace4d6890903a11c6617c891082c3058438c47e782ce1f9a0c6c18d15652cb605e80bb16572c1442386830e652ca64bd89e30c552c9e0ef877f15452c9658685410676240a0ffcb070a8207fc0e94b2380821b323f2c58d0fc9284e583854105ae05bc509426d908e08dc13643138042008c587833b05be0c4c2a882328ec706ac1a487628bdb2c1434189eb030d0efe0b8816f077d03be2f680ee8dfb041401b86fc8bfb1e742fe8790957b299455e45dd8bba000c3974b21890a29f258dc46b07f92bbe42f855e95c70d6402a416583ba0b5c0b244f185fe13c2472c0bb12c91ed6587848b063e239210bc5ff042d1ce63bf87388b67007c1d8404f8b66013c30545b38e922c2a144c3b31515013e3da8b0d15c622cc10b804f16220d0c2d9428785120a1a571c68716152b7e43d842d1db51ed6585894d0d0e26fc3da4507845a1f0c28346fd8e861bf2548c0b315212b0618f848b084523764e685f514ee23724c7c6e90c810b4e008800f00d618344c7876285630ac416944178b1a105a541c07f160d27f63068a87064527d606880eb09a12606162863280132a0c004495d93d620b242ec2d500ce07f224cc5390931188e5868343118900264fa80088bc72c342f18622904f2c341a185b290130854335898112ed1d060278b0c8ccb19ac4c08a92898b2c341a484c48a2b14540a6450785821d021b6c25f140a183a133c50704cd0d2e140895c85bb15f4404412d85ba04b4583433791521c2a155cb0d06762172138c2711ab2036c11d8d311a5e2db46ad408d904e0232062c33706d9030606280c084ef09dc1a540c78db2031a106c20d16190a8615082aa835f06bc332411382262c3a2fdc11d0bf522860868ae2847b08f4582459b8456166a429c8531621207e4508b108ba727f42e9455f93fa207a29dc3c50a75033e2af80ce83cf079c5874aab95de2c2a551c7491581251e56f8b0e8bbf2a142ef493b954620d2437c541162120de49d886e82632aac58940a1814204c23d8c7b116210ace53c82b282b7129c0ad43ab87562c2a1e9c83707a51f664a387d88c1f042c307472f8e5e3b4258ccb0d08ce1312407c0a3101d22ae4558b12962f007400c821c803f008c00f821c962b14fc4b244278602109c1f647ed8d3a0b143f64b018ff22c02584c3210369166e05c859a960720cc1d2807296030cf448a4aff870a00e42f04071960a02ec464406f80de01c41294af98dde078c4448828954305bc550436d85f60db436d4aa18a8a09220e7c1cf160d29d65508b0c840b29d455a820495ef27ec45549a983ea177236acab50da925764ae89a88fbb1c9c3ee4af385be0cca576c3db16250eb61d684c086672c3c1998b3d0709081641b820495d70c1c23b48438afa0bfc4214ae5941220a2127c09d0456093a56cc54314652b3614b81ff0c2d05e614b817891a305bc2be88d11065093614c824c91e3127c0f084eb060a29aa397ced308721cba046c82b011a23c2106c301041a039e07383ec8a0f0d3c5874079961e0d3c2ac807880eb2c14244806700e90ee624f8507077120260518250849b028c12645e3973e178a221c575088620221b2c54106c90b4e169813905c907be2448af681830bfc06081ee9527) (ReplayFast.packedGroup 6 0x1ba21a4cb0d060e0d22402c94310c11d0e3a1885089eb28dc27a8804973f2c4c3e14aa79ca22c345878e6707022a9a52ece5b14b92e7623a84670e522294586474185aa1d025cdc0a905ad2e664218a30972f172c19046bb9d7a1aec1d08ec8971b3af4216868c87431fbc1d089c28ddb33343768cca8baf2c1405d84850bad13d665b84f4963f399c58786f317192bce1888af289eb2c7c27a4b959cba39c440247bb95ae1eea48fc3b3090a247a5c7cdaf053a36b22b5c0230042026a08ac115023a15aa0a5c149029615aa00dc0190036026a5c6caa515ae1eca2a9cb110aa6127c4c345ad9ca229d42d689c28cb7196c43d46f182b61bc2547ca8f13952e2e31d8eb0969f1f0c58942b7856e0782518c0a90c4128ae72887b2922f28dc4e14565946e159244bc9c9122e170a01dc67700751b6e01b8896867f0cfc36d469d934a1a72508c6f30f4d1ece72d875c82ab28ac547415382aa054a092c1f50135020658280b1010204923aecb4b17191bae53087f48d5f2c4445188528d43176459045859cb6227c5a58b8e8acf2c3418384c50b09054e0a986a08977163c25d85668b83006451845b3937e0cf45a74365914a1d72029c365161900ee4a687b2806b00d40298444805f00bc01d84448a9b2c1c0ee87050a99043e2d885f71ca62c344f485b304e50426084810f0b81135e27584d68b33041c08585988c731abc6a28cb519421efc2d486388b6b366423285b48dd31ba422386eb0c8127e655489b3908e32da3d3caa50f4e26ca4e5c465124d20fe5828485107d048e183836a805b04c45088828805706ac4e589f906b62c1c016802b160a2c2c4a08485046e2c1405d812295ab201453a49f9961606ac4158b06908308dc420828c88470c841d984228f8f35646ad82210f8e08724b2c5a7144e17dc7338b0f13d22c7c1394471961a25bc23847b3937e1eca473ce5d0b59212e5408632876f2b5442543b5876e0ed2435c5b1144e21d4154475d90e21afa0c6c75d12c904de582860d031a04da31ccb05196a18e45c546df960e06942a086de8cb73af44fc456b91ce196c58685bf161d026e04d856b10d52e462de83a10d15248614089211a6124ae18f858d091624aa4a2c2971289296614c8a588d5f35143574b8f9dbe3b245c6caa513660e861d08e7096e7163c5b64031960a02ec01842a5829a1624152458583ba0b5c2c245ef961a0e245b9457181720edc2f742a5854a146c2b84269908e1cf41344869845a21a25c5ca2b0efa16aa37cc6f907462c325c3c2370099135e24f84d696e314e40b784d709a212a42c088aa91b30b14160869883731b1c0dc830501d213423dec4a9103d1d0605d872316e21ef22fcc5f90e811ade5208abd0d6d0a061408a3b131223642d34b8593f62c4a5c1c5f7043a289a5c0ca8f08ca249a362c46b0d892df65828cb516f92dfe1e388aa96fb1efc2d4401d890200741888b0896f7120419c8a7c8a1b2c1416a850c968b2c3c19c8b4491a715f4469468187661a02541c21108fa32da077c0ef16191ec658887b1150521e643c8b0a90371d2440d45998cde20ac2cc4b7993f62c4a1c3c387073a13021c9ca4316990e1e1c9838696ef20243f04557961e0d542ab81dc96cf169c51348798dfe21e25a9ca871122244a26cc4d916f61352341cd9908ca3684141456d960a1a0c2b64211842228ec4c488d915511abe5bb8d4f131224846988aa88cc31984357425d8b5e202433187e104b900ce5bb803293673a344d949c39d1a270a345ce8d0d151fbe74589c28cfb1fbc33e4b4b8fde39da227c44f0cf91a4e6dc869284e309c46c8486d84e2364a005c2710015036e06d8d909013036c6c945af81b6002a096c12d0b5d16c609685b08b5704b46c74281850216aa32fc2810cbd084610885aa80d3176403440c590da077a061c0c51619030606180c0831f12a40c742d3868a0b4a39cc1110e710a8633b880884ef0a8413b4a07940e2d9a4c3c98716210d5e1ab8b5295ef2bdc5894a3996962c42501c7c316251f9e11487e68eb728e458646fd820e1bf2089c1130eb517ee08a85fa820303f408080f701ea280a054c0e10151228608588a080270f0c0094ae381c62b8a4c0c21513012a8e4548aa2831b061c0c6456d8ada2c1242fc9e710be26ba4a5c8ad1296157a3d9c8a70f651abe33186ae84bb290c12e46af8d5e09725bbc2110cbd2dd66cc846508792dce181827e96df036c0058d930cc52db62c0813093fb058c3f241cf858a073a1d4c747108e27f2194c3290751186e30d8b0c81530ef405448f791ee2c1a0c7c49f031e0cb25b5c3bf09a111ce5c9847305ad2da65438894831f063c30c4b678e4220623efc0a70fbd27d618289f507d12d660f98a2e8ab72d6458743a98752156a239cb0d060e11ca048c091096d194679c8f410ebe195c0fc865105250596382816496cb1f640ef4a35960a019c51a4b638766109a563c68312b90dd62408374914304441e388a09523085431949cf8aba05c424d84d2930f14e40d285cc92df17d40c4414f829e26ec4b745118a220d8a402cac7100a28da3a5c29908562a422e9c8a712aa174a04ac74b0b9901a61358094807300e4034844490971c944c3463b946e273c1d0863a8fd3009c0ee4477845a08dc3f485668837027423b40ad815a106a378c3570de2))) (q (ReplayFast.packedGroup 6 0x9ca005cb1316161f543e9800b004e2c44183846708360152013cb0f16161f543e9802712f6002c583873d162219d41ed8a870ada000429b873d105619dc183857d08ce0d0c054806d104e188c1d984850dc2235c25382d7134217640128a5f170e1d3a036c57d130a1f8a013c00b060e2c2c3e987d508ce106c01380551621009e00584671dce3aa4650865f1b0a036c490874504fa363458587cd0d060ab4422843f1b32368423287d30faa08b42be8f391cce35145838d2f0baa20ac39e85a7144e23fc58f8b110a6e0d0c0138b0700160c1c233857d0a6e0d0c24f847d160a01b400585370492059c1a18b0b0fa61f545878b2700021764590406d84961b82013cf4d1b8611f42da8b05172a3ac42cf85a100da2c3c5438f4d08ce2c1c18385370686226439e882b1dce2a8c3bf8b27111a3dcc2fd802717420ecc59082a11ec23d8c52d844714662a4453081890dc621243fa406d904e188c27c8f730f261654517879d03960b7202acb0f0afa2a1c55084670686210c38282d70ace0104169877f164e048c4468754804f2c3c4468a8706ba228446788c108160b8a005cea91942197c6c280db12421d1413e8d8d16161f3434182ad108a10fc6cc8da108ca1f4c3ea857d1e722c3c5868aa715461dfc5938b110002002c01d85b3067a3af4582842d07be02a4398888d054e009c0b7853900aa1c146e18f4d124e2a1c4cb8a5d0bf6134c75882d71d8a2b8c166859512fa19647b581f90526070c7b98656804f2c2c5868b0f00161f543e98b2715460ecc19e8b07130a0bd42bf844b08f5002e58587d5161e1f4c5868b2700022a8c3bf8b111d52361465089211b1a197c06d87450f9a1a0c553827d055a211421f8d991b4211941168f391a8a3b9c005816f0a72167c06b8f4d150e0bd444685fb1b86249c52e8eb102e234c42d385a10322129c2958f730f263d847b185170b2a12c428e804310220aec58e8461083607745718027160a185452f806d043e0bcc0fb41919d5229747588e511cb62c3c5438f4d0a7205bc7338953161a11946cc857d1e72361439d84d306120c144cb88a1153a3af45c686bb0af610b476284391126227c50b8f4114ce1ad42da875f0c3607e432182930c96120c5bf4171961e223417a8a871e9a14e40b78001045a15f479c8f7308fa2c1405487050f26165457182d702ca134c3938997153a28fa06bc539093e12641938055160a19ac42380d30afa127c39d8539009a139404a40d38a7205bc2be82c5160501562d080d280172c3c5858b0d15461f543e9877f16222c9c77383811d52361465089211b1a197c06d87450f9a1a0c5538e5104fa0ab4422843f1b3236842328f391cce35145838d2f0baa20ac39e85f50b4e289c7b988ff14ba3ac454382f5111a17ec2cf85a11b8611f42da8b05196e186c323843b001602a46e18b89161a2c3c7738a87111a17ec583800108ca15f46c2849f07e616bc56983c71142035c0b885250936128c0c883bf0aba0fe40ee85d909aa1e840f980550a161da20b8cb0f150e134c26d8171077e143c31888bf0c3a292a005cf4d0f263d847b18517028e10bc2918ebd12c210b400585a51e82120a30ec7710c3916be7548aa714ba3ac4323843b113e3ce475e8b8d085a190c21c85ae90f73b1443d81c28c83190437289c90d3516be44985ae8c7f093c509441b877a106a1dcc5a101a7167c29c832702c6210c0b7857d01521c140ee8ae30c7e130405780a3049a0aec06983b883272c1c38d87991482064c318442f961e2c341c08e511e723aa47338d85113e25f42178f610b2a148453285cb08ca1774291868f0596192c15386b5127510be44f8f39085a10ba490c65f12412e86754884517412e8e43687e097432c7c21f89899d7a10b44c44b83972a29725bfc48f0385262634689888cc7091c331442f92fa3dac32b868f10fe224c7a085971eaa10ba1ccc39903ed194632882809447007c04d44418fde11041d048858b7a2e44220c381110910e6754887f12c23b4476984390c8611045c1861a9313224c4c44793885a1aae3478a97054e1aaa348c2470d21198e33182928ca31e4c5ab45af8cb2192c2d7403384221e4c01945af8b5e19424c4c7310d5521ee43f86571e821d7a2d7cf410b5d21167338b0f0d122b5c22746ab8d52227c123897d0d230a4c7b586638cae070a207c5231dba103a165cedb059519363268f688b2f165c355465d8b2e3d6a32cc8450d5516be4228f5a88773b2c77043df9d921a4213ec5af0cc5091e7cf865883f33e7c32e41c39f3e10ea005c24704e208ec6a785a71312363415c8a4312a62a947648edf113e21147ac8da1124e396c7388a371d623b1476d887b1e823d547b6848f1446002c3318679089e10fc34688930d6a07e413e83df1f8d06e60e181b8935326a40ef4af396fe2c4a2ebc0110bad225e44b8b0c872b0e541c3494192822c2a00ec023003928ee3ea8b0a8e73043439c47438ce61d0a3f3caf3161d0cfe1dd833e8c7318e45824571845615c2096c5ab0259128e25187e68dfb1a1c37e4a1194222c7a2d5c2810b5500ce0198a3a966b10fc34741238a8a048a23ac47508de03ba52ecb0d1ca22972594cb29161d29ee291842d0c95263e0b081e092cb281c5934861867229ea428cb0d08ce2cd2374ccb7171e2592372c98f0dca) (q (ReplayFast.packedGroup 6 0xf42059cca107e6289a005cb0b00163aa47338b0f1b0a32844908d8d0cbe036c3a2827d1a8a02cc33b810102e2366434184651b420ab4422843f03aa3d3425c82191d7a10b43468dc3124e2c7c3988227160a32d430687bf108e11f40c885a9133617b45838d311ca6080c36c8eb10e963b1415488b7059a103c15f82db0b2e299c7b98834844f04041378e53044e15040598b0f02e22c2c00581d5165a27ec1a1846701522d8c1d982d3000225542bf871d111a00b41f683610496163c02084c1064214fc49281dc85a70b4c58583da85a709bc7298227161602cc58786770e9222cc2848826844f399c0b884651b0a32844908d8d1b3236846e189271cb639c40058b0b016604040ea8219085a3af4754865f01b61d143418b1f0e6209f41568845087e1a3425c8f4d161e35145838d2f0baa11f41ae8f7309ea190c5368eb105b63b14165822684df02cc587800b0ba62c2c55183da844f299c06b421b93d6229c580421993f62c3c54389e3140e18641378685112208643c08b4116510866587889115a6278c4a78685129a086445883da84332c3c54386770c5626bc3bd89b5109507567548ca10cbe361406d89210e8a09f46c681710d060ab4422843f1b3236842328101161602cc33b800b1cce2c3c6a28dc3124e1bcc0ea8b05196a18343df884713d611f40c8822d0b52266c2f68b071a62394c10186d91cb63ac410c8b0b03aa02cc33b823c84333af45c686bb085a16343a58ec50ac6026c15482cd081e0afc16d8f73049107560b88101161602cc0058b0f0b1a2cb4255834308ce2d8c2d080a9076612140ea8b070a82058c2cf870503ba2b8c02081d3043200ec1b08309043622c435f421b83d20f6a10cc91f083a086c10c814c83ab1cf423e8941046e08b427d856902f71764038417196161f32080cb0b016619dc0058ea91cce2c3c6c28ca11242363432f80db0e8a09f46a28b0d1ca20e044df88a7007619e43448f731d7a10fc216868d02e22c1c69885a71b86290c553873103222c1465b810116161f32080cd9907f22cb46d0861b1396190c52e8eb114da3b140ea83b30b1a058c2428801063a18dc21284290b3e116c2d080a90e0a0774571832102f604042a384e709ee14b20eac2db05963d3453384b901ad064655185b30fa505c6586882b0e7a17d453b896f08e21d943b08b3a81673aa4650865f1b0a036c490874504fa3634059800b161605c41d984670542064434182ad108a10fc2168d991b4211946e18927163e1a3c21384b91e9a3b9c7338d4503aa3af4398889f05b61aa47b98247052615f40e18a8b0e26195c10e8f6b14ce21fc7628eb1172a16d42d38d2f1a6220ac39e847d196e08b42d48b05060e0d0c59080a901c60b5c5358b8701122e5a0eac0b300162c2c0b883430766119c1508191161e109c4fd8a870c3209bc49f80ed14a2295439388f9090a02ec59080a901c6167c2d0822d03aa20ac39e847d170e213436e88e50b12100414a83a3123a24dc28841d5960e15042be816f0b2605920c8c7cd161505c6650865f1b0a036c13e89210e8a36340058b0b01663b9c7548e67161e2c3472883810cf21a2421f8dc314862a9c2168b0d01da3af4398868d113e0b6c6e18f7309723d343e68d9908ca36844938a5d1d623b1443f8a6701ad03b65878aa306ca0f6a059cee71616002c7548e671b0a32844908d8d0cbe036c3a28d450b3e16846e186611486211421f817108ce10b41d9842703223af434680b316161f32059cd99081611946d08b05196a249c3df847d163e16a45838d3107f22e547588f73085e009c6ac8d5b044208743e38227088602cc3a58b1d01da18da0c8c3b302e2119c58582a1085a3aa4650865f1b0a036c4908dc30cc21d145218845087e3b9c0058e67161e36346a287cd1b3211946d08927163e1a3c2058b05196a18343df884713e211f439585a905c60f445838d310db217dc16980270e962e547b988b71d622a5c323889f10fe0b6c0c881d4885f1cc444f82db0c86192c762887f0491102e1d98467054212ac5c48b210176038c2ec853f02c613ec583882b0e7a2e1a1e8c64f0da21b3a1e7c7bf04e50d766a28ca11b32370c6c285d508fa1ba2101ce671ca6396c73884651b322c3c6c28b95074e080c2da42499e86197425c80d683ab192c7a1865d0972035a0b8cdc31dce002c7548d85194224846c68f7306ba36642328da1124e2974758842d08163af4762887f04923b9c216835d1b86102c75e858d07662c2c7b98485017607543cb821d02e218dc18e80a91a5e058c38287e50bb22b8c4bb84c107a20f3c2ce4249960a32d43df847d1a6209220b8cea908ca361465089211b1a36646d0892714ba3ac4762887f001635142d385b50c36190c0b8440b9616002c5878b0d15460d941ed43f988ca36646c28ca10b6a17dc1f9c7350b6221ac0a485a282e3197c6c280db12421d145218aa71b1a36844938a5d1d623b1421d8661108a10fc1ef889f05b6192c7a189c702e10d7658587cc8493197c6c280db12421d145218aa70e621984422843f0d1a227c16d8d450b4e0b8c2fb861b0972190c12480d685c7289c3be85b085a72c1439581870db21d2c154424993fe197210fcf430cb9043e1398735021d072e2d185a88323148c0cd8e5282e3197406bc5970d21009e7338b0f0f76) (ReplayFast.packedGroup 6 0x208406a8299072d095e162853902de08b44198257074a1302217cb0500ba050c433442796161f32207c0a90ea507565ac81d48817210c3828aa1134e0b5a094cb05027a04a211ecd85194227a411e814b03ea20e453443539cb60492195cad3127a2c2c0988ab1161a20ac2fa840705661cf44e6867716720cac319803712ce20f42f9835314e20bb2191c93d140e0c8a1f9c6710a0904967348e7102490e9e1d38604833b22240ce89d88433361453a8219146d0f8658b85cb0c7908662b5814b04310f3e4eb89e50cee0bb4418883d0c650ec65588600874f04fc2d1423d9b0a27a42b5801b01360ad411e40ad9a8a02b21c0caa50f4e15ac00d82b5124d06fe6a281be80173284005435d96160f6a171cca105c5011e023812285c72c1465a83ce824b36146508a370226052c1a585a310ea049211ec87504e5086650b85b4833732845be416b88320c44261410f8b7a2e442df879a815b27a42b5801b0296285c15a863d199a332c43a86e70c0900260048b1280ab11946e1892680172c1465a87bf0695002658585db00122c3c0058b0b161a0b4a004c055160a05ac004810f015905ae23e8b06821f215400540ad815a2c4424f8aa0815b0154582810f161e015458280091616002c7338d85194224846c6865f01b61d1434184651b3236843df8cb5069623fc379827d055a21144428b0f160a19ac11e8ee7108e04841e8844703363d342dd8cb51ee6215479c80ac821f11f458340ad9cce32844908d8d1b421efc1a588ff1ca6396c7388d450b522c3c6e1847d074e34c4220810f1d661aaa004c055160a002423e8b0680132c3c585800b00122c440b185410b1a0d0c11682d308ce12ac1d9849f02de0c1c2be84c50c461ebc535816b0ac2077447884ed0159002602a8b0505c6399c2328d85194224846c68d991b42015458287bf196a0d2c47f8b0f00162c2c1698e531cb639c432f80db0e8a1a0c379827d055a21144428b8d07521f5410c8ee7001212e47a68ebd1a8a16a47b98dc308fa0e9c69886bb021e227c75982db1d8a1aa412382930386195c7b58a67085a21fa171c47d160d002602a8b0506ba3ce45858b0f00aa2c1400483a91e9a2c440058e671b0a32844908d8d0cbe036c3a2868308ca36646d087bf196a0d2c47f86f304fa0ab442288851a8a16a4423860d1ee61f5416982191ca63b9c72d8b8d1ce2224c1718dc3074d0b8e79c8b050cd61aec44f897d0d6a091c14981c30cae3dac7b08f6314b629845318a650a96150c4f0883105c6067a1aec47d160d0b8e2fc882682b327bc2ef40559616002c58782e30016056442a805485c70b4c586420386ca2c9a0acc203161601540058b0702b22c4458782e308150c8639e894084072c440ac858d045a23ac05d8485015212ac48f89fd0e0a2b8a0accca11b0a2c3c0058b0b1b3211941378d4505a6056469785a70642370c101432180162c2c02a8b0f10aa056458382e31dce34bc6508d851b32119413782d31ca6396c73389211b1a197c06d87450d061bcc13e82ad108a22145c68ebd09723d347b986bb113e0b6c35482470526070c32b8f6b14ce10b443f835d0f0d0566587800b16162c4402a82d302b10b8e107867507b505660b7854110aa02ec24283430152119c183857d098a209c1d982d70bf2199453589bd045a167412b80a707b2236420e89590f450156587800b161601541698b0c80ab2c3c0058b0b0faa1f4c0ac8a9f05c60c845888055081509be4908d8d1b42370c49341bf960e34bc2ea8b6680ab2c3c0058b0b0faa1f4c0ac8a9f05c60c8477385bb15363ce4650865f1b0a036c490874504fa363434182ad108a36646d084651ee6399c6a28f4d05a6281417a8e530e0e19bc4a98055160e34bc2ea882b0bd2169c513819f11fe22140268dc306ba21241018eb308821aac13786e5031206fc3ed405596161f543e980551621056658587d30faa2c440058b0f05c624f4190840b02b10da62d38cb708fa34c2191cb2711161ce20accb0f00162c2c3ea87d305c624f41908ee70b76399c6c28ca11242363432f80db0e8a1a0c6cc8da108ca2c446e189270de609f41568845110a16842cf8f391ee635147a68819150e0b4c56988ab0e3618647298ab11cb605647388cb706462c1c69785d506ba13d47598441152e1aac34782a7113e3d8428b83690a42051c43f83b10c910c8e58587d50fa6015458842e396162c4411683230b1a0b8c5858b110fa61f5402a42e3960e20ac39e847d081619dc22b8b8705c50c8e75e8e671b0a32844908d8d0cbe036c3a286831b3236842328b0b161e002c5888dc3124e1bcc13e82ad108a22142d0859f0a6e0d0c79c822d1ee635147a682d31ca6396c5c68e7106462c2c58887d30faa0152191cb071a5e1754415873d08fa0d7427a86bb054e29b44be86b508ce0ecc31182470cca13e41498b870dba070c393865716d22a62190c67713760f820accb0f0c6a0562137cf63088e28b45b441bd8e0e09ba0accb0f11222a1c306866b13e2153c30f819d0aee06f42a181e31062056218ecb831d610b8e05d8485063a27540bdc0bb09f605ea02ac0a900a90b4e3e987d5057f1f64593426f950e0c8c5b242278fe6077a10cc94315f9043e7298e67161e351408741d59ec22084259817185320b72005cb1300162c42080c66b108e))))) (q (q (q (ReplayFast.packedGroup 6 0x1e4c7588145150e22440b98e511cb62a541fc85b5196e356c3a6866b07a21dac35b818e86bb2c442be835d08ae114c22e844b15a614e40b7834f0faa0f6c17a8815111e0c2441484d300fa149c2218a0886bb0f1c5b883090faa2052196cf39152e191c44f887f12fa3d04131c6b50ebe198a0e5c5a3024a34c406a8b0b162211946e180091b0a351465081c11cd22a1c0b98e5104e632dc33583d10a860bc436789930caa1dfa0e0c4650c7a27a465a8e51032702a4205418f865a1cea0b9cad315420c1c23384a9031e2dc420d857b08161bea0a2cd9908ca370c0048d851cd21e542fb85b50016007c39a80a91592102c3d241299d5236143d9875d1422394472e8e69154216d4543832d0ed6356a092cb0b16220354421857d1d5214e47a684651942197c6c280db12421d146e18a430cc23ce40048d8d08fa1cf44158b05196e3dcc06889db01523b9c6cc840b0e0a36847288927089e396c3d9843f028a07a45518673045a0b5c0b28125009a1cec2e687271d62212441e83350bfa1e4c2238f6314b604a20a2cea91942197c6c280db1242370c3308745148600245858b1101aa11f458280a908163944227843f08ca36344ed8d991b42249c3d988430e0a1cf40688ee714763dcc65b85d50afa14e40b7859f0b423d3479c8d4505ea051417a8e5b1b3236146a28ca1024a2a5440c8a0712ca22942da871b078e1b5c0e541459d621e4c7b08f630a2e148453281470bba2b242d4868f152e16d4449889f12fa08b43e983db0d6a0f1c12382930386195c3af8f4110fe191c4f48e691032265c39384d302ca2b8c0ea41298dd625ba06acb0b160e11f458280d50176064c39e8009028a11744a081290afa2c142448b0b105619dc427898506ba0db45c3822d085e2514584414581aa3af4650865f1b0a036c49087451b86290c3308d8d1a8a34bc2d38b070baa2a3c33e8b0b13b616d472e8b4b172210b434681931b322c447b9847d196e2c142cf85a11e9a119479c80091dce224c0a28ca10cbe361406d89210e8a290c72e8b4b07420494169414593121cc47b08f630a2e227c2908a65028e25f456482610d6a28dc12382930386195c3af8f410cb618f473482d28253283c13640d583262734650865f1b0a036c49087451b86290c3308d8d1a8a34bc2d38b070baa2a3c33e8b0b1056276c2da8e5d16962e446cc873d16223dcc23e8cb7160a17d47a684651e7200242be80a902523b9c0a281e9154619cc2cc822d05ae39a43ca896f014e0e8406a89450f263acc31e823d07c221d472881e1060e00140e0414580122c2c588819302523b9c49e8ad3160e0acc4e68ca10cbe361406d89210e8a370c52186611b1a351469785a70baa2a3c33e882b13b616d472e8b4b1722366423e8b0509121cf451d8f73196e17d42cf85a11e9a119479c82f507b60c8c4558837111e39a43ca896d10520e8434b8699042a20340a2857d1b8600246c28d45194218f411e83e110ea39445048537060e22ec5b541459d661e4c7b085170dca1474542814502e6111402e859483831d8413141298afa24f4583847d160a1224585873d147620ac2fa845d0cee0de44a0884f130a124c5c3896d12d608b44a28037025222ac40a8743060a12a43ba82628327328432f8d8501b624843a28dc3148619846c68d451a5e169c58385d5151e19f458589db0b6a39745a58b911b322c447b9847d196e2c1439e859f0b423d342328f3900123aa43ae80d11dce11ec5858b070e7a28ec79c8f4d1622361465089211b1a351469785a71b8617545478f731056276c2da865f01b61d1452186610cfa39745a58b911d521d74004847d01a23b9c0c98b0b160e20ac39e85f5154619cc3ca804d1d62212441e87930c823d8c0e08b070bea3d8452d864114c61fd453c84ce83270bd42be8d99160a122465b85f50b3e16842328ad308da14ac3e983db078e223c41481931d621e4c7b085170a4229940a385dd0d1e2a5c449889f12fa1ad412382930386195c3af8f4110fe191c31e8273076639a472888611032265c548876f04c511b6569800916162c44583847d0e7a03447738d85194224846c68d451a5e169c6e185d5151e197c06d8745148620ac4ed85b51cba3aa43ae86610cfa2d2c5c88d9914763dcc65b8b050b3e16841a78f4d08ca3ce417a822d0fa60f6c1e38001111e20a40c98eb10f263d8428b852114ca051c2ee868f152e224c44f897d0d6a091c14981c30cae1d7c7a0887f0c8e18f41398e691ca22064350872708d911ee75e8989085a0f7c3988f611ec6145c449889f0a4229940a3897d1592098435a8a37048e3ac443d829288db129c24e41939cba2c1c2fa85d51a5e36146a28ca115aa04941308a870efe333466586ed03261b5c37381e281a315f45828489161620ac225845d08ae19dc427898507d60f9c5c3822d01a211b2238cf4d1e723af4216868d11261cc444f897d0d6a370c0048d851a8a32844c482471ec23d8c149851f14c6148453281c3142e168c564865704c215943af4127885a15f4166897d0d6a091c14981c30cae3dac3af88211e820a24093887e88db25140944443960a017401c846c8883223c414443b88ce106a21cc5710d99098e4e788f6825304a413181e088131c946cc43a58c9e10221cbc5f5161620ac4df8a3b092625bc36d40d5888e) (q (ReplayFast.packedGroup 6 0x12040218b11060a0c4407484d30952149c19183848087095c50b85b5036e12040b781d50086204457f82bb07fe051a0dbc6ab1d6627a411e8605196e19ac37a4047871e011a0c9c8d91565063e2f588bd106e0f6a0b9cdc308ca361465089211b1a36646d089270afa03445858b1101aa14e40b780091a8a134c1e583d707c60f7446881271a620b4c2d38144828f1144230839882832c2c1698ad3139a11f4415859912122c141ed82150912223c2218ae48007034458582d31a8a32840048b0b1622035429c80d10afa05bc26983cb07ae0f8c1ee88d1024e34c42d382bb024a039432f8d8501b624843a28dc3148619842328d8d0f9a36646d089270cfa394472d8b4b17223dcc2cf85a11e9a39a40a2857d1b862c2c79c84810b3a0a6414d829d072a0a7c260821d000616d44f48eb30f26111c228862903ee05045824127858a2c2c588859f0b420d3c23e85f5036e2c142e684890a922a4c0cf859d05360e545a388ee824b328432f8d8501b624843a28dc3148619842328d8d16162c4406887cd1b323684493867d1ca2396c5a58b910afa035429c816f0b3e1684004834f1e9a3514268812508fa2c14421857d0a7205bc39d84d10952129c1e583dd065607ba092c22d060a0f8c69882510b4e0b4c14c829b053e39a40a2821d0fde16d4185818e81a32c4406a853902de167c2d08009069e15f442181471dce112c22e859b0e0a03440928aa1060e1c4c50982d709a203cc15d8192824b3dcc7a68f39024a10b475e8ea91942197c6c280db12421d146e18a430cc22c2c58880d50afa002400e81290cfa10fc34685a10b3e051c77381731a8a034469885a706ba1cc4153844b051208742da8e5d14ea3ac476282cd12fa1ad47288d9908ca098c12381271e820a4c09f81490596070c2d186430cae09cc7b58cb7145e064400d8e690381064e02087b706d50346585847d0e7a03420b9cb0b0f99051e58880d50012049400e81291d52167c2d08ca10cbe361406d89210e8a370c5218d4506f2051c3d9835d1ca2064c0cd41479ee62c2c58880d51d52072c75883790012049400e81291a8a32840a38d310b4e051432f8d8501b624843a28dc314863d34330867d087e05cc6cc8843069e119479c89891ec6298c50b85b51cba29d42388aa1196e32d425383a904361a820b9c57d0a7205bc7b98172828f0de46cc8ea903963ac4650865f1b0a036c49087451b86290c3308b1101aa05bc2be8009024a04a433e843f0a72167c2d08f4d08ca3ce423e8b05196e3dcc05481731312102c28b8e51028e396c50f437996161f320b9cf391ec213440b9898883973ce4092842d1d7a3aa4650865f1b0a036c49087451b86290c3308b1101aa002400e81290cfa10fc34688930b3e16847a68d451d8a21fc7a081cb16161f320e5c37916223ce423e8b051ee602a4131840b039625f21bccd310b4e0d74398889f12fa3dcc131435d8afa3aa46c287b30eba394472e87130f8e16d20e5ce510b0905ce1838a2a825311945858dc31b0a32844908d8d124e36846cc87cc824b2c2c58880d5108615f4754853902de3d34650865f1b0a036c49087451b86290c3308d8d1a8a049469885a7025207a455187490a7e39a45a687cd087e36646d08055028a3ac47b981731dce117422987670ff201ac58284450152219438282d702ca0774408873b09a605d441d41739942197c6c280db12421d146e18a431d5236346cc8da100aa284423d818e82533aa406a8b0b0012072c06a8b0b1622361465089211b1a04a43e68d991b4204946988d450b4e01544218dc30012051450383c706ba2a1c183846702e6106c423840b16090d767288e5b152a0fe42da8cb71ab2356c335884707a212b4026800504ad072e75881cb1dce2ce4585803b0cee26fc1ae885b115a217a0e5c46d16162c4406a8f731b0a32844908d8d0f9a36646d081251a6235142d380551d523d3432f80db0e8a370c521800908f639a45438a07078e072c3d9875d1ca239740b989b307f1072e7a68b0b162203540928d310f9a3dcc236847b1cd2281c1e38ad311222a1c55e8009075e3aa4650865f1b0a036c49087451b86290c3308d8d1b3236846a285a700aa19f421f84651e721e4c1bc8f6314c6147c2d18a1711f216d40e580a90816211c728886288f73aa4650865f1b0a036c49087451b86290c3308d8d1b3236846a285a700aa19f421f8f39001228443c983791ec62994531851f0a42168c50b8ac90b6a0702236cea91942197c6c280db12421d146e18a430cc203545858b111b1a1f346cc8da1024a34c46a285a700aa19f421f857d0a7205bc7a684d1060a0c1c7288e5b0f66063c7588a950b6a087411688650e950de67548f390f263d8c53285210bba1a3c449832c831f3ce47b08f730f2504a66508ea901aa2c2c32f8d8501b624843a28dc3148619840048d8d0e8e0f1c3e68d991b42015433e843f02523b9c01d835d13ce14d43ea41299b86328432f8d8501b624843a28a4316162c4406a8d45024a34c42d38d8d1b32368402a81291ee62efc3a38ea91e9a3ce4004818f1ec23d8c2908a6514c6147c2ee8ac9142e1a3c2da88931cba072c1968eb1028a29d45438172831f2c2c7b98bbf1a8a32840928d310b4e2b4c2be8ea901aa2c447a6865f1b0a036c49087451b86290c79c80090252) (ReplayFast.packedGroup 6 0x3540938b0b0cd601444e68b11004600bc23e819c80a3000c0058b0f00a200ba011c003024e002c066802f00062c3c589800b06721ef4032816f15a624f45b6822d0382151403e82550982008c2cf8b1081cb3284140847d1a610336588847d0dbd01f60058b13005e000c58783390f7a2c2c093866b00ca03945888545060e119c4b1896d11b2063c15540238606008c268406580062c3c01780510015008e5878339004600842898519019a11e42438b1c80a30ce423380470a8a15f40b7830709a22c442ac80d10b3e01940208763024611541c6838b071201f41f782b701e60b3a017c127160e11f2012cd851a5e04b4232892680172c4c58580251622072c093866b08fa2c344e681cf0afa39a47288003161e370c58580251622072c1a785db08ca36646c28ca1024e11f469882811b1a36844938e5b1ce2197c04789c101b62dd45218b4d12a6043c586816f0a720694335802f0ab2261c1038f731e9a3ce40c9822d1dce002c0b88605146e0e843c98eb313d216d44b880670912032416a8051056d073e0ce822c8397049c23e8b0683830a5443941b98b422c3c0e081b6804b3aa4650865f1b0a023c7288003161e370c4e080db03a234c4140874514862d3421f8e6912a636340e58b110ab2261c1a785a10b3e15f40b781a50a723dcc0938b0b0cd62c3479c84810766014423281b9091a00946cc8da10702249c72d8e71039e2c440018559130e129c1a781a502de15f44df845d0872226c2fc88f30459073e77381cf0459064e59c87d5032507561d9857d15160be40f041d1824e11f20e7c16f0afa3d340b881d50f263ac451b8e7d0ad6026c0a283950d8e28a20dcc15b0afa05bc27881a50a722c3c2ac824f03ae0744126862106aa06e457441cb960e049c23e41c182b614042be806500be188421c809d089225141fe41b7961e0d3c240855912e6215c20a8413072a1c5a028cb0f00be0144219419d961e000c2d0834f0902069429c816f0afa167c00e81710d8e074c2fc88f3070e0eb20c9c9e7129a14d20bdc21d0b69002e4e680031ec2002c25788c30dea17e40e741739cd21a4c3ac8112814715f4051842b07660fa20a3c9e914460b8a0a2c09b07360abc43941299b0a32dc1088d8d1b422e3c49340cd83c2090c58782df03c20334199412780062c145878b1102b602a4092c5d70d9903a62448860804b130411f89f480072c440018025001211f45838b0d06720356586854502de0c1c2be846715422c6406a84d1137a01bc16b40e5927a22aa06acb0d15422c642cd82d681a30c1c2338aa108360b5a012c0251621023e06d827c80f7171c4d389fc80b319dc4158868804b000c0048b05004a2c3429b833b0a02119c01c84a70d410096585800300122c14225845d161a14dc19d8827015200e420582d7160e009439e826d1281010e586853706760c0c1c4861280732c342be8307118a14cc2638a3c80072c4c0018b0b00122c442a8834f09422d4401c847d0cd6211c583804d0a720c9c12b403996161f340018009162208b458283b9160e20ac58284890aa20d3c5a884a1063e163405d88eb084605ec02e823707062a4401c403586da06d2017c9cd0c8a1b443f6400b9042111c03d82c50be1000e0688b0b1622035429c816f00120d3c2be884300063b9c22e845308ae19dc005894316162c4401784a9167222ac3ea896915ea205458281e9173500be585803b08ae114c22e844b0afa2c4429c816f069e1cec26980e507ae0f8c46881270faa1f4c2ce8af5098200bc22180350a521852005c01d0b361c140058b0b0cee15f41eb83e3036a23441b682c50faa16741ed8707098217ac18a804d046e00c2005c4d309a20b5c021805903c213040478141045a04942ce40038afa03445858b1101aa14e40b78009069e000c00e83b300162a8418384670a561344150804301d208b402381e10982023c092894480172c2c58880d50afa000c09480d11e9a39440a285db00860b4c7288e5b1cd239c46cc8ca10cbe361406d89210e8a370c52186610cfa2d2c5c88009003a351410e800b0b5a0e842da836906a5002e7b9852b1e7210b475e868d112611946e18d850e62262444f8a2f12fa006c1318a371e82196c4f485f7001602a457182d6828b3ce4001842d1d7a328432f8d8501b624843a28dc3148619845858b1101aa05bc2be8009003a04a433e8e5b16962e4434688930766034429c8f4d1a8a134c1eb83e307ba23440938d31045a0b4c3e685a702e225147348173043a026c35d85b5113e27a44be865b1e823dcc1314141858a20ac0eb412595f6185405389ac81d315f4162882b0c7d010e14c80a30b39000e5858b1101aa210c0688ad3127a000c55084a90a56149c2e482d312da063c23389cd0a7205bc1d98b450542095c0c940039b8611946c28ca1124236345858b110f9a36646d0892715a60354421816f0cbe036c3a28a431ca2396c5a58125000616b41d085f7001602a43828173095208b416b817103d22b8c1ed8a090881000e5858b1101aa0344569800309520b4c3e68dc308ca361465089211b1a36646d089271a8a00241a781250a4e24f42e4896d02de08b40b881411a62169c0a2896912be067473487d50a56197c06d87451486198433e8e511cb62d2c5c88f730b76210c2be89cd0a72167c2d08f4d1e72))) (q (ReplayFast.packedGroup 6 0x4445ce80bb0542117c0268b8701c2038c597819880f30d3c0928ebd029612145858b0d14ee17d47738b131ca2328432f842d0766370c23e8cb70f9a366405d892f1e9a12e43e98f7300f20854549866f146a0ddc5ce81971a8a2484734899d174609746c28a4308ca363422789531b42249c72d8353021e1aec346889f05b6035c12c87a3079101e6585873d162628ec0a583b3024a1f3449787d3161a3dcc25c8f4d003a02ec6cc812708fa32dc6e1842d0baa20ac53b85f51dce01345c3892d109220f42328199033a072c7288ca10cbe361406d843d148639a44a9808f1382113c58989fb09723d3475e8ee7161a27344e48ea9082210fc346807904de396c1a9811483971a6434d80a7085e13042be8252833b3944650865f1b0a036c21e8a431cd2254c04789c1089e32dc75e8d2f0f9e00bc09487791cb6043c6a281bf0d761a342fb889f047a0b6c32d80d680f301e43c4878315a1066641e884913f62c34543877f164e225c438888d092224642f14125961a2c2c58981cb16162c4c3e68a3b161a052c1a78485024a0854339837707b61b0408883650e52063c0cc8ad315e62854414412596161cf458987cd1b32370c51d8b0d024e167c2d0814b08fa32dc2ea882b00d229dc2fa8ee71ca2328432f804d125a124c424883d1b0a080c23280db011e39a421e89c11486113c0c78f4d097227ec5698855034e3aa4092814d0b4610fc7b98d4504de16a41a987b30b6a3ac406683bf0afa033c0e0889f05b6035c0ce80d0824b2c2c0a5873d16261f34415892d161a28ec2498203031e215475484b91e9a39447348dc31942197c6c280db1b32119421e8a4312a6023c4e0844f009a11f465b85d50bea3b9c69787cf005e04a43bc8f731cb6043c6a281bf074217dc066823d0249072e5878aa306ca0f6a0cec9e9073607ec35241259d66033c44f82db0249063e05d834f090a0c7c2a8858d15fe23ac211414d869e1e242ac8783017e28fa0a5c47d1609050e16580d6825f2c3453b88710b2104b61dd8318824f274c102412581a2035a08ac6bb022901b603681f30135045644f825905b6035e53380d6822716ac6d040f3962e007c58440f18dfe077c3bf88d481ab3af4216823081a3191c56f40cf885a2a5a066c42d0d1d031e0b48acc8163094c1f58ae707cd020623288fe80e3370c11e406d8916045430286ef016210ac417841e80d31e64388873d0d71017e58287bf196a32846c680330c7100e658289e70509009619a893e8043006401086f716c2220a005c0b500d1000e5898b110006004c005834301a9000e0018b0708f9000e5888025160a000c25284a70bae28c2012cb110026002c1a1853708ce00e2005c00b004a2c2c16940258006004c0128b11068615140b780d10afa0c1c233804109a2048c07885a100bd0096583802508f90196183843a80c31f64030405f834a15140b780d10afa167c02087130d96076c0a640259622000c5828013004a02d45cc40259622000c0128b0b160a1d042ed40258006004c583800b16163dcc7a6806d105617d46e18025080e1f6437f805f0ce60f6a02fc3ab00c90096650865f1b0a036c69782810e8a290c3308b05090a3b9c00983430a6e2c1c4158cb700063ce42be830708ce2c841d987e30e260a8420d80e30b42167c212820905aa28cc16b86e10ff609042e5814300b6059c12282e5004a100c366805e80db2c1c415806d07e619dc3ec887900cb01c4583405f88a22e82009c0130006154c583847d1626000c0098b050e82276a009cb111626004c585800b161a0b4a009cb13085a0ecc5858ea91ca2328432f8d85011e036c00180130f7e017c65a80330e8a19e46c68f4d161a3ce47b98dc31486113c21f808102de081c0d285390b3e2e242d08065002611f2032cd3111fa25c45c08e5b0f661a3c24685b5152a3ac454b82a700ca004c586800b0321019677386ab065a019440f861a8103004c583847c80fb1e3424985b280bf2c4402f40618f1a0f6a02fcb89017612140098003161619ac0ad82d5161a02a403e816f034a14e44218b990bb206bc03083770bf204bc36c87f700be1a6a03ec013160e11f202fc0a7058a2342009cb1316222c14001815b00262c1c2eb8b988027000c586800b00be1f6458587cd00fa056c2eb826b160a121458585f51056101c16a8909045a067c24980a70e120f6c3bf8a8d00261d0c31082d700d61c64063850c80fb19cc1ed407182b6175c1358b050176121458585f51056101c37f82d5121208b40cf80a70e12016c54680130c420b5c38c81e1010201ac19b83da80bf2c14001805f1086056c2eb8a3080cb145c22884b1029a11841f6405f9ca2328432f8d85011e036c69782810e8a19e46c68b0d160a000c5858b071ee620ac2fa857d1d523d3479c84850766017c34182d50176056c2eb80a90de2113c0928a3105ae10fc55382ff0c4e2444051807d00e2016c032407d8afa28bc0f08177050e104c1fd898907d226147734065842a28ca02fcb0b0f99014610082bb056100be7348e510252396c7388cb71b0a3284089802f10ea16c2017cd8519420a046c68da11ca22c345878173146e16c40a583a6801700bc001800b161e017c1338b10805f2c3c00587f1001613ac58780031622127c06740238a6e135a005cb0f001600bc19c8b11045a) (q (ReplayFast.packedGroup 6 0x32dc05c842d076601b44aa881d025e097c69881991006156c017812907f21e8c056810f1d5202da036c055161601e40348677161a2c4c245834f00be01c405c80bb076610b400e87d51ee627ec25c8f4d1ca2328432f8d8501b62dd46e18a431cd2254c0478679089e36640038cb7016626fc1ed87070bd61d9c05e82c5105613f46988199005e04a41fc810f171a034c2c7858300da3aa406b40d3858a13f405d801d002e034a076cb0f1546174c1ed40b7971a02da06bc9e9016d02f6035804d0d3608dc4248781092a10bc1bd858f098502e658987d5161a1f4c01b89fb016619dc4df894d15de2b4c57b89af0bd61d243b38aaf079e01ac5378a7f149a170c5248935141901c602a818f00bf2c2c03c8b0d16262a8c2e983da800f001c5898426800f2c345858079162601a402a81911cd239442328dc31b323614650847d1a620a046c68da1124e396c7388b0f0cbe023c06d8b750cf2290c2278953021e0d3c3fc80b30b3e001c0c88b0f0ff20f1449589e7122a22b41ed40079e9a12e44fd8f7303262e3405d801d085a0ecc0038b130fa9001e4c68111115a255440e86d70a6a097c50b89ed022a200c18d8d450b1e162c3d185a70b923aa410c85b5155e02dc00389e880ab0154589842680ab2c2c58987c316162c3403c8f7301da22b4589895514021b5c25c80b91942197c6c280db1b32119421e805f0d0604bc6988da100aa3944582811104362c3c0478679089e39a44a9810f171a396c086853505e6207412f887108b63af442387f90f7e32d433b859f085a0ecc07981b5085602f47a681151a8a26e40388a951d6602dc35d8ec501aa3aa416d80d71576053c16586051b860b2205bceb31d7a1ecc39880b6822b0bcc58785a109c625cc1ca81ed03d61b7205ecb0f160a16342a8878505862bfc05e8a25042609e2076cb0d161601e458287f91626263205ccb050ff22c4c4a689e7122a22b41ed4069961a2c4c58580790cee2c1c3e5882b14ee01a41cb40b794da190c32382db028501e6585807900262c4c3e14079962601e458587cc81672ad453987ea80f32c2c5a78e511942197c03c8d310502202413e8b770cf236640598b0b1b0a11946c686831b42113c05c8dc3124e049405980791a622c1c05c892b0b42167c07680b905aa1c2403385590b3e16845858b0d00f22c1c059834f01761214054801d016e02a416a8709076615640d2892b090a2a1c0ec8ae303fa05f436640b784160d341ca829102fa07742ec81af016e175c1bb85f906fe04f433582570d3503b66508d450b4e12e47a682810cbe2ddc6c28d8d0d0611946cc8da11b86249c7288e5b1696202413e8679089e2e445c68ee716162c3400e8f7301da04847348e7104321aec44f82db01ae196c0b7811513d205c40bd412580122c4c5878b0d0e46297475e8ee71e9a394472d8b4b0d76227c5c88b8d05b612e47b980d704b20b4a090cb1315461f6457640ed885a39445c68e5b1b0a3af475487b30e62227c16d80d702de09640b8817b14e902e67288ca10cbe01e46988281101209f45bb86791b0a3634341844f1b32368423280b3160e3b9c5868b05196a1efc2d888ff1cb62d2c5c88b8d1b8617dc54a86bb113e0b6c0768e5108ca366465080791a620a046c28d8d1b4232d458287bf0b6223fc72d80b30cbe2ddc3418b4b161a370c2fb8a950d76202413e8679089e2e445c68ee7113e0b6c2cf85a116163af45838b1302422e242a8807901662c1c0b180b882433d3425c8f7301ae096432d82d31cd204544f440ed8012186c32d8f730972154c7a680d681730c7c2c68481083202e409340d1908e2a8c30687d9037903360b881e0818f05dc06340b39616065c650865f00f234c4140880904fa39446e189c10b3e16845858b071dce2c4c5868d9916ee290c22780b31e9a12e44fd8ad301c2280c7548d85087e11946c68da1124e396c3d980cd0296069c0768f731cd21204738812101760344033819c81a335142d382191d62033c44f82db01ae034408a89e90b6a2c5c00f81ad08c20752090ce5101662c2c50184651b86366465080791a620a046c28d8d1b42249c72d8b0d029639a47388f730cbe202413e89c116ee290c22780e11d5210fc3d980cd09723d342cf8b071dce32d44b883f904323ac4067889f05b606e40b780d71a8a05c40a380d0822b15f40b781c102e20e7c04d82a5028902ce585817901661c8c0db800881673944585817908ca370c6cc8ca100f234c41408d851b1a36844938e5b0cbe2ddc5218b4b101209f44e0844f172225c45838cb507f216b4582866b108e04845c48b0d16260494587855109020c7c57f872f0d1e099c035872b0da202cc0b98e690f7e3b9c3f882a90c0a27a475980cf022a227c6a282db0c9221fc0708ea91ee6148c3258248836f0c7c2c688eb017612142cf85a117120ecc2118ac100ba10942148383073a0e5458e82d105cd06b66ac8d5b162e007c1108a1716922c741888589084506762d081b683332c3c6988b070b4e06b46a288750b96156403380c905aa0ada0cbc7cd162505e658987c282972c4c551836507b5049e2508a3903b90496551836507b504560b7817902e223c2070cb1315a627ec55d893d026101e65858b13161a17d44158a770e7a052c242812500f22c3c55183b317121f340938a3b07b6) (ReplayFast.packedGroup 6 0x142406980af052e0b7c029405f88ce167c00e822d0fa61f544bd807b0842130402f84fd057602242c585890f6e014c30985f90612242c3a4899880bf2c4c585801b157e000c03d87d50fa6017c5858b130faa1f4c1d9801b157e002458880070a82000c2c78a9d11b6071455181a880bf2c4c0038b1100362afc0048071150e000c59e897b0766017c00e859f08ce120419d854113f62c2c33b84210e6602dc0f0858b0b1216040f9874b027204ec351813103c617e44aa833d0bfe1c52044c017051e05d4030407b8faa1f4c2e98b2680c302a458880b9000d016e5438b1300362afc004800313f62c2c33b8b05032227ac11688470c1a180c0c38203003a108451284c103ea158c3ee89d08037006c58989da8037023c585807b00c2006c58880a9000e0d0c59080e30766119c332882b00b61404310405b815202ec24282d5000e119c1d98b11068614dc183857d15d6188416b8275014622641a080a707f628cc34c828702ee0754060805b01e622e435986ad05ed018603d8b0b00360b5458980070176074458883430766119c332808f092620ac59080e30152121429b83070afa188416b88990682067c0448007162214dc589811700c21d2c06040898112016c51e80c0811f001c585807b173e2c4458386df00360d0c59080e3015202ec24282d503a22c24116862102de05c4186401b960a11f40728007161601ec5cf801b003a1ec40018b11000e1b7c2608b07097e12d411682dd011d0396003807b160e2c440d285410dbe167c2d080d0811f031c0f0401b96162c4c3e98b0508fa001c03d8b110b422c1c36f8541034a167c068807b160e006c2a98f4c8037399c7738dc308ca3664585807b173e36145898b0501ca1cb44938ca10cbe036c5ba8a430de62c1c1038d3112e216d40968055113e001c04782ad0cfa050c16d899f1622167c0d2854108ce10b42d08ebd02f621fc76281ad060e05bc47e87d5003627a415f8e5281a32c1c23383070afa05bc0ea827511fa1454063401b8afa006c1cd851b018d0226585882b017601ec3a0848505aa2c4c5cf800313f627343ec85f5080e19bc1168189033e1dfc37f81df01e2016c46e821711d2238c55c86ef166501860308b0a80f72c4c58587cd0112001c23383b30afa0c1c588853706860764004848116f6140400e85a10b3e065c004800708ce15f4588834316162c4c23e8b07008e08b43ea84c101a201bc03d82d70381065e58281ef040a059c11486230c2613e41b7825107b206d2044c00700ca2c441a183b31616119c332857d060e14dc0ec80090a02065c05d81ef02ce08a425384dd04122c1c415873d08fa06f45c38a33011210bc0ea4197885a3af47548dc31942248432f825d1a8a064c3f08a4308ca36640ec8d850e5a249c33e8463000e00242df83070146119c5b1821d00ca3b9c5888b05196a066c3df847d0b6a2c1c698814f032e2a9450d80551d8a035443f82db024d082658884a70a02001c23383070686011c382816104f5049e0bd8f4d0aa2058c093420596162c4c3ec8aa307b5080e589858f0b1a2a1c59e8b0513d619b430681870c06216438d854a8403044455c85c504d507f6589820f168620120fdc30705ae29aa0c7c88d005a15fa0bccec510fe05ea0b4c1690d6a063c0bc829282f7299c35a814b02f60a4a0eccb13125905ee0e1817302f607643a841f996161f0a0bcc1c302f23d9c0ec864c83ef07dc0f384c283ef2c3c02e8adc83db19d41ed41eb843a009a0edc97d02e5076625c8f388327064c436415582aa272a0ebc22d0089050e75e842d028616fc0a240138c8e033c00941c194b20c1c2a2816f06be184c26e81c103c2146c3db41d1864a08b20e7c9e50bbd03ce0798006839b1e0c47d4137960a27c409b41439cce2c3c0a1814515ae1d62096ce67161e267c09641bd800e119c0de41cb88ce116c0238a24838b122c40183730e65006e00d8a3d013506f619c889883732c1436883a4828f239c5c5413d827a241c0a341b79cce0c72096c91715ae04b20d6c12915ae04aa0cec06b0ac5066626083a31315065e13b83291cba0982059c1c5039a02ca0c9c65f0ca224820c7cf6d03f105ee7b6887682f33db424741739ed621da0b4cf431ea9053e72e8b4a82973dcc12341478d160f7a0a2c5bd0d19050e345868c827b1a2c347412f8b560ae2096c63b138504ae31d8eb2825328dc75940278c7a009a093c351024d016602c8b0a824b0f6c5894045896e23ca021c043008904860958b04804b1544012411d8faa2c4a08ac3b1162501ee03d8b0c8223003c2eb410f8e0a24e2079c8cb118e1a62076c223151205a412a40d796262abc56585c8815f02bc14c80d39082268a05ec523085a0b2a05cc705015226aa05bcb63101d02c604e822b016102ce17689b5135d02b65898951140204c203dc345163101e617d812c806700cc4904071925e0f0c24580bb00f501b618f8481082d01a6451893880bf1c6c543813f023a101442c858f11b5015675e842d0e6100be6508b05196a1efc2d84007800e08b2009c42d0599001e5888b0b1626001c00987c2800f2c2c0038b130f85001e5898427161601e45898b0d01da2c2c586807900e23dcc25c8f4d1ca2328432f8d8501b62dd403480551b86290c02f8e6912a60d3c589848b011e19e42278d99000e)))) (q (q (ReplayFast.packedGroup 6 0x18400485511616000c005822d1626253456989fb0b92160452c8ab5000e119c2cf87d50fa619dc0e785550a820d0c085894b111e1d6c59f8199005a20a4069c2c504a618bc24a80a70d39034603080090aa22c2c001800b045a2c4c4a68ad313f617242c08a59000e119c2cf86770aaa15041a180d11626002c00187d50fa619dc4a585e715dd03463ad8b3f03320b1412980a702ae054c4d280d1111e00b445040d18faa1f4c1ed85e50e2900e633b800300de00e2066cb0b160a19b400589e70372018400480070a820d0c001806f08ba112c2298b8516261f044ba8b3915a608b43ea8af70a6a1d6c481858114b2078459f81f5058a01a41ad809509e6067427740cb8ab22522060caaf162502e6586846f03ba1f1401f85b6816f253458940b5929a2bda057ca87160a183442385ed04d1028e030800880f701ec0b684d8812300ec005408f96261f52045cb130f99022641281dc803708446a285d50035020617f86c480af0d640d8805680fb2aa45558cb680f7022c048400380c2000a036c00b00c2000c3778829111e1c1c583882b00d900e601c806880e3001c588833b0016278c4bd85090c162d4c1c880528073002c5828847007101be0058b050cd62cda036cb07001601a44148799111e089a034caf9001501865898b0b0f85012658382c100921c3202fc6870ba1016e06c88c8808b01ac41f40358eee1dbc523403396262afa017c99f028e27cc50d40139d52286c009402993ce1834543889112f6244a00ec0331621006e554815480172c4c0058b0b0f99002e00d8b0f000e2c44014848b067600740ec8003001600bc16a87b50ab6097c2ac81e7128e2c2c39e822d128212ec3c481cc8017006c0038b0f005200742458b110676156c18b8b070ab2251c0f3806705aa002c15b402f805202ec00e82d500362c3c0038b1109160cec105838d0716156c18b8b7b0d4216842cf80e302fa23bc29f8290803b2c4c58587cd003639a40038b0f0b7e370c6508d450326248401481d91b0a1984344874514862c2c4958f4d085a3af46cc84650e5a249c379814500b6007401781d9008900be0df85f7133e245c02a803516162c4c014800700b61cf400e8941109208dc415822d0cee076400189fb00362c3c588892b0176122c19d89bb12860f4c38187a3083200bc3d6825f066a291201acea91436035416d817b0afa10b458785bf1d7a3aa450d8ec50fc60b2c4c284ca803b016c23e8cb716161cf44158ebd085a006c7348007161e16fc6e18ca11a8a064c490802903b2361433086890e8a290c6cc872d08ca249c3798145000624ac7a680bb1dce2dec00e8215045a2e1c02f81d90069017e69781bf0bee267c48b8055113e1a5402f817b1d5221fc762812912020f8448484c312b61e8a02dcb0703b201160b7801b161e2c442808029000e0cec23380a9003a018402387050452129c0b080cc806b00a400d8b0f000e2dec071801d0152119c588833b0a0215f436682d7008e14fc3828a59131d00ce19d855100d1002e05d82d5016a14fc58a817d001500be05d8b0f091607da014cb0508fa2c14019866d160e2c4401481a500362c3c2ac80070676251c2a087e70b3e2c2c2d084c1173e05bc2be80d1005e26ec2fc81d680672c4400d8b0f00521564003833b128e2c1c5bd87e7161616842608b9f0afa01bc017815b164500be00383070afa119c5838b110b3e069400d8b0f0ab20cec4a381ff02461b241f8822f151100a60148b1316161f32014cb0700b636646988d85005e32d46508b050f7e044c04080070cbe00cc404812f16de119414182ad00362d3473486f3028625c46e183f9161e16fc4cf891700aa10b46a28ebd16220ecc233801d00da006c587801d000e119c1d98481160e016c582802916262c2c423866d00062c442a089bb12861e8c11687d502de15f418385010396095c14b8945009a01141ec8707006a0aaa036cea914363b1406a82db0afa0c1c20d8a8b043a009c32182cb024d00a600d8e6908ca2c143df8cb51942197c01988091a6204bc6cc81130506016c5838d85005e02043798b6f055a2d346a28971000e2c44587833b0b7e3af47738481085a29f40a18467003a370c1fc899f122e015444f82db00523d340b78047098205ec43f8ec5045a04a416e81ea8053006c5878b11000e12ac1338163005201b202fc42d1d7a245c02a889f05b6286c0bc405b83f22c4a00dcb0b16261f3402f807100362c4c55f800300b601f43a0858f00f501f602f807105aa02ec14381770b8a2c4c00d805b1622001c1a185a1090a0ecc23380a90f2e032c20e81e1084a022400882fb00fa14c429e88ef051a08b203ecb0b049601f422e85b881131fa40d7407b96162c4c4fd81ed12aa063a038cb0500b611f202fcb0b00b620ac589801b157e000c4fd8b11000e002440b873d03da2cb419d8b051282255444685d30e3a15fc116848b046e24ac016858f00b217040b5829705be00c448e844d06cd016e02f8b0700b62c440d280070dbe15042d0859f01a1017e588800700b61b7c589801b157e000c585894303fa1e8c11682011609016e0038b111626006c55f800906762c2c5968b070a82000c33b805b00be001c5888b1300362afc004805b06762c2c5968a87000619dc4a1820f0f4608b43e987d507b62c9c4bd87070c16) (q (ReplayFast.packedGroup 6 0x2c44882ef000603cc08086ef14961c844ab80a3023e078c0038b1108fa2c1c2a080c301a6048409880c1037a00040ca862d132220c43d580b10e0a007401e81d2837f22a406840b1800e119c2c08061077a02c20decb0b012906e6005889105de2a1c00180f3161604043778a4b0e4e047c0f1800513e211f458381ad036a2c4400386df0982001c585885309e608b44e84045961e224406989e3008a18aa0dbc3b7162506b6588800b035a001a0dacb0b066101066cc8b0b066100f601e8041000d06b61a3833b0f9104f609e81ac821b1cf447a88131129006e00d8b06820b04140868094811b0a2c5b9808c80c72c1403189dc83632c3429b85ee80b7016c58240f58cb203d2065c5d5019503fe07f85b6830b2cac0c241af96162d3a0d6cea9085a2cd203ecb071a5e1cf403e4081877602020d4cb0f071e2bc20d2c7b70aea2a22073cb0d0602039c428419f8c221fcc51089a8823f1c6c5298b790ed903de42a800281eb3d340ed814a81a32c445858b0d0326119c5b183b301ea0d0c54386090cfe206c11a88470e921c9c06883e5161903460058003014611f44f887fd0b422c1c380859f10de02fc11686dd0516047c2c680d081eb002433a8b0680af03dc07a80568167071c0e480b2831f2afc589414b8296063a019c033167d01a60348002821f043c588419d8ca62c4a0cdc7cd162501ee03d800283332c2c3e98b12832f0c84585402f805e06da0c9cb0b0e92211c58880d301322aac024cb0d160e012415141918e8a19841c9401b9a5e006a0c7c1c30525036e0308d851942197c06d40d181a22c4a066c0cd1625030e0618b12830f0d94589417d94762c4a0bdc7d3162505e65038b1282ef22845894175931a2c4a0b8cb3d162505b640c8b1282d72574589415d86da2c4a027c04f1625055e36a8b1282ab1f4c5894153905a2c4a0a8c90b1625051e29d8b12828b0acc58941438fb22c4a09dc619162504e64ed8b12826f1ee458941338fae2c4a097c40d1625049e3878b1282430f1c589411792a22c4a089ca05162504465588b1282172adc5894107959e2c4a07ec7d5162503e64a18b1281e727ec58940ed956a2c4a072c7d31625038e58987d481c30e3c26182d905a21eda03ecb0b13f201f206fc57d060e2d5449840d38016038400140d1960a211c54389fb15a6221c09b40cd90920c3a065ca831a8a370c585801b02aa32dc423807c818b182c4cc875705d1030e5698a850f51010e586846f008502fe0cc8b0c8143028422d822d01862c1416a87090222026416b80be81872c2c58987d30faa25ec061894308b21af45638b0d08b601c40048b070a6e03145858b130fa61f544bd80c31286116435e8ac7161a116c0f4803f06c20c2448540c58d62000433d83db0dfe27da061c22d00c2026423583b30afa02043108adb0072075205fc15b022202d413587190d6102d658280d902660482050cb1316161f3204ecb1305ea22aa04ac3db1625024614c80a0811f0f0438c408d84521382038c677161500260048b0a80af03f407c88808013002402b4031846e211c01840578a0e2c4a01dc16f11a500e606f8056805b032c05f4029816a2c4a004c0070016018400183430a822c4c4fd8ad3129a00240d28b0b1672023c098822d0b02119c52c802d0ab200e42ac81a5129a1504027803b12f60f6c487875b0e3a1b1c0f08a0b02ee0e4442e8028807300e42ac834309120324105806705aa0e3c15b4039960a279c29a890f0eb6078404681f5018e2c141ad803909be0252016c003162627ec0058ad3129a2c2c098858101c2018411687c114b2001c233808f167219dc00481a50a820d0c587804f007625ec1ed80c500021c74125836100820ecc106802d000e119c1b085f9049608340f0808d03ea2b62016c1e1160a05dc16a80bb162900a64c98b0480132c2c061806100122c4c001800b000e1f4c3ea802d02c601e4014809115de103c066402980c20024003800b000600b403c8163045a2c4c569894d13f617242c08467018615041a1890f0eb61304129809d0e0a077402089a7019a01840048b050016279c586854106862c2c1e683a90caa00a41c8844b06c500b6005800300c208b45898ad3129a27ec2e4858114b22ad400384670faa1f4c33b81cf001215041a180710216252c447890f0eb62cfc01688290982034a038c00b000601841168b1315a625344fd85c90b02296400384670faa030c004834307b6013c38380cd00e2122416284fd167e0b7c5ae876680e32c4c005800307b601843ea870715a625344fd85c9156a16040038467045a19dc0e780090a820d0c0688b1300c2002435e89bf000e0d0c00580c3020e041433b874900e2033424489a5039e000c4fd8ad3009a20f438f882904be178403586670ffd0346026883d01a229644578151121e1d6c59f87df11b103464d789d7082225fc41440c380c2002400383430006002c19a85510aaa2c2c0e7867708ba112c22b84530b3e14a42938b8516260344071897516720094569822d0faa01a41ed870715ee00e40f9804f0b022ad405480c30cee073c07640c3809a039441e811303d2001c2a085f90bd6133406180f282271c540c487810e3e291a079c15d03b903b6162882301da2cfc4df80370ece26bc03589d706fa104412f882881cb26940a8818881c7) (ReplayFast.packedGroup 6 0x4c58880d3000a2c1419880a9002207a4451859f0b420ecc00384670686060c00a854101ce02fc0d0801b067d00560018b07105600943bc87f28027028c03c81ef02c60604583882b170e08e2007c331000e2c440088b0f00f2001458284890aa20c4c12d80a9098200740028b051622001c008831304b6018426085a108ce0ecc1a18b0f09122a4c03c85510006002c0078163030208a4583828f003620ac39e84e90b0e17841c28013071603a42cf8b87005225e40c68581002900762ab822d0037001458284ff0a0500560af8617012e0952009c005160a046c08c8b1480230ecc005801101ee224400181b7161603f41168005160a03cc003846702da1c9c0bc8b110686005408b81210e0e2c9c00982370f06201c3b780a30fe62c9407388e48027002c008889100060bbc5858179002a045c09081e90cde001458280a901e620a452a802500262c1a00ac00b0022224400182ef01e620a450a813080272c440fd800680232c3c00880131622000c0038005160a02a400a8a5503f500565878011002608b40038b0f000a2c14054800316220044079800b05de0d0c414825f05ae0cfc087898302c9004e0028b051622030400340119616000c079800b05de2c1c415873d002200d45858b071056000c0bd80d31d5239a400f8005196e00b40308d851b86006c0178d2f027236642ea8d4501e6002c177811d0f9601b42328ca1029204fc2d1802701b624843a28a431422267c0038b0f0b7e004c0c886f30066033c16d8011101a212441e86471e9a293c52680150006002c177888f003a02b200ac0950bd206243fa871f1ca63b9c00a80bd007900d6414888f012a00d43f9403d843e05a2008c003161605ec079800b05de0094339866f0022223c50a8828805b2c2c0028b05161e12240038b110686000c079800b05de00b40a680c90ab2019c0d484331052295401e8b110b42167c0028b0500ce1564030800705aa08b406382b700a2069201ecb07004a19cc50a8010804b2c2c415873d0c65007e001801f14a2294c2d18005160a2c3c2448b11000e0d0c65b80611b0a03cc00582ef1942370c012800701a6119c001801f14a217545838b63142d00960128d45029a03242ac81a9056a17dc01e8005160a019c5888559161632dc0308d85194220ac39e8633042a066c16a8d9900ea16c415b8d2e807b34c402085b0804b2c2c6e18005196e01846c28ca10b521f042da401f961e2c440038343000a32dc58280611b0a000c079800b05de3284414825f111200b46a28dc3004a00f400f866903e6119416f85f704660d2c20488cc804b002c444825f161e2c440038343000a2c1400180f3004900f66e18b0b000a32dc0308d85194216a42da8330804b295c2d18389004a08ca019c917027900560028cb700c236146508a7a8023000c00582ef015a0252002c22d000e2c2c069846700c200145878b1108fa2c1c423866b035a000c079800b05de066408e8011015a2bcc1d9870703d218cc16284fd060e15f4032804705ae0fb403980eb14d50046585800301e6002c177811d00a6211c33580151616034c030847d160e160452c8011000603cc00582ef023a19ac0cc8053000e119c0028b0f1622150442381ad058a13f45988033034e0074447816f11a2019409181df0e0e029c38285f9007a181c38581410c420ba445c8b5b0add00563198707111e2854414401196160474335847d160e001c2338005161e211c0d6800107761c1c31982c500c213f400880151622001c2be82d7008e068c039405380a6001c58580d316220014587807908fa2c1c0b18199023a077c0f4806503b9014e00582ef00062c2c056888f022e001458780d308fa2c1c061866b035a03cc0308007045a014c2af88b9117a01a4529871b149629fc0ab869f0d36029c162883280d306b458580d308fa2c1c0028b0f00160bbc00180ad022e08b402980070abe22f445c80610cd601bc0d680d308fa2c1c0028b0f00160bbc00180ad00a6001c08b855f116a16044478b1102c6119c369854300d20992037c69f0d36029c162883280a716040308a59000e2c4403c855102c6167c2338541164a1d6c01980b109820aec0ee810f04a6168401e84f309be014c1b087b707aa0cba034c47f00d206ac170880a80d32c3c5888551121a2c1a00ec00301e6002c1778a151051001600582ef00062a1c00280f3027605e400e800b05de000c543811f000a05c42a18b0b020203cc034813b112228fc30680c3108e19ac3a48aa30bca034431987731502248c312401d824228540984005961611f458381ad000e0014037801d03d22a8c06880a90d5d00760058b0b108e19ac00286d30d9e1954037847d160e2c440b18101150e18344f88891035a001c0bb806f00160bbc0018a87023e2c44178892902fe014c01e801d03be1c1c0f241778c3e06640ef801d018306ac4d3401d800202a40ee400580160bbc0018a87023e2c2c08081e30372028c00288df05e206cc0bb80d10129001658881b901461544005889105de2a1c00180f3161604043778a4b0e421c9c08f81e3000a27c4003847d160e15040d681b512ae007447084f3023a08b43bf89d108ce167c2d080be803b06e4543800b1122255c0df80a3000611f45838b11037a00740c38b24803b2c2c4238a87037218343c7866b0c66))) (q (q (ReplayFast.packedGroup 6 0x50c003c00f16190006585800b000606bc04c859f02b616843618007000208b41988095002600543c68b0d06ae11bc37c8108802b000c58280b505aa02ec0e84013800606bc58381bb0d4d001e0018005001a2c2c35881e9000e1e8c009400780062c2c358800702b6026436185db1616002c00681af000600140f4822d012a00840a181e1161a2b6c01f84c8802703940994005800a000c00a80131622004458280d9158900560d78009160d0046005800d02860042009cb11000606bc5868537068611bc04c80a50afa0c1c23983490c4600541f8400d800a06bc001800d16222b145828009160e11f2006cb0b001a1cf40d78009160d00360018b0b01b22c144238003035e2604052800d003d0046585800b01fa1e3400881de801f00145858003001e1cf423783b315862c144238aaa80232c2c0aa400f835e0024583400b961e2c2c0058b0700122d3a005cb110a02000c00580dd000600141ba8b1080170014001873d0016211c588819d014a08a4482898106e90036040800280172c440018005160a03641ba40098076000a002c0051615001e00c8002800b2c440048003000a0254116800d000e2c3c583873d00e22d3c5aa882b009a08dc0018b0501b22c4457088ed00d61bf402140058006003458280bb160e1cf40038b11161e0d3c116800f0b1e002c116800f0b1e00345828005017600740ae891a80172c340d8800b071e130402c400f800600345828007161e122c05d811300022d3c583801d01f201c45b6809901b2009411b807700c6040c07d8088800b000c089800d160a2d3c00e80f9000e0bbc4478b6d0c1e08b456d8b0d08de0012006c47d160d001e00e8b0700e203e400d800f00060034583801d00e22c44003834f08fa2b8403583710016050c4538126801f2c140c280af0332004c0ba897b16be173a005c00316222c3429b830704fd001e00e8071001e1c840038105002627ac0ba897b14bd001e001801b001e1c84583873d003a0cc4005858d1e9a16242c58b4f1b0a35141388d2f047617545ab87451b86290c0658023029e198433e8e67133e04b409e800d01762a1c0038f391622167c06c848500ae016c41f839b044a28bc03580270252033c15386a9029605cc4be8011002e0112013ce6713d2394c0a1817d01e1004609480d4801f000c00d8a87160e1cf444e801d001616242c58b4f001a02ec06680711622167c22d8485107e04d4035852f002e003c0018b07003a03e4038811501c6062c0898715024e012c00889de801f003c0a2822d004e2c3200bc8b311620252005c00d045a000c00d8a87160e1cf400e80f9066201c40058111021602ec14687ad113a0fdc00b89b702a6229c24b89330f3e2ab200bc00301762c44586853708de116c242805b0fa203fc260400f8006006c1fb873d113a03e4175879f0f2201ac41f400d801a2c1a005c003169e006c5438b07021a36146a282711a5e08ec2ea8b570e8a00746e18a430e7a032c07c83310046053c330867d1cce267c096813d0176001c79c8b11045a038c072800b0cea2c1a005c09502a20274006814306123af402a85c1050e0a343d68e53054e021c44e809b13d204ac762800b00b610d2003c07100362c1c39e801d01f2038c2c1817b01e608b408a81070b1e001c0018b11001e2c1c00e85830b1e21540bd80e300e226dc43e8037026e0bcc014847d160a02ec0158003003a160c2c78b0f10aa02ec00b8b4f0116026407c822d01e62c440f480ef08ea0b5c0ee800502c2020c14b808c805702540ae8418801f2c3429b8b4f160e007404585830b1e08b41a781b108fa2c1405d830704fe003c1c780850af215cc0704007961e083c543897b165a02542b6860b000e1eb41fb878b0f22201c4d8879f08d2125a014c05f02a1009e00185370c46037a011cb070baa36146e1807d0b690076013873d00462c140c786771056121400180d9009a00c400e4027960e002458840239622002423e8b06803f000c06e822d1209006e0018b1100122c1c0118b0f00fe15f4052801b003e2c6a011c00301422c4200fc00300c22b6c116401d800611ac2be8681045a2b6a00dc003162202840018b11161e140400cc0390d610056263807b05fa14fa009c16b03250046184801101ca05f433a815080232c440048b06801b08dc0cb400b80060b3458685371e72116c237824b0b2a008c07a4007846e0b5402680c4800b000c5888b0b000a2ce45878307001a2c1c1f283310156122c19d822d01fa001c0d88a19006e01ac37e812516be20da003c0030a6e2c3c19d873f00062c3c2458019013e1cdc2188995086e10041ff82bd058e170416c8978800b2c445878007001608b4280800502ce129c3fd400b80062c2c1f280f9001a2c1c3d1800a801f0244001400b8176122c39e84190622002c33b882b009900360048b108017000c11b8477108e01745704007800600ac0064005800607741da809280072c2c007800301e6002c588811d02b2001405b80090cee00a459c804f12f6035c58380ed02a202cc415873d143a0fd40cf4005800a2c141988011002608b400a83311622001c1a183b3000a2c14233822d0002004424481ef1526058c0c08b0710561cf45c38238802b1c8c051401386622c440038343076600145828467023a003c0088707045a039404a866f164e) (ReplayFast.packedGroup 2 0x2c006800f161a050c002400780060264024800703e200340058b0b0286038c55181de800f000c00080990d861534252808e800306bc0008009160d00060098007000200160058003001a001458581450e7a003c0bd80e300221dfc0ef8b050c161744077847501b2051c4e284bd101a04ba009c00b001a)) (q (ReplayFast.packedGroup 1 0x7a40a18094800b000c005800d1616000404c800502b61b0c04786b103d2001c0a18094800f000c0008099000a056c361808f161a14dc05c4005800e) (ReplayFast.packedGroup 0 0x1622002c001800d1616026400080051726129425382d70172))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40004800000000000088000200000000804002008a0000004a0000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40004800000000000088000200000000804002008a0000004a0000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40004800000000000088000200000000804002008a0000004a0000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 55, 58, 85, 87, 91, 101, 114, 123, 157, 175, 179, 231, 234, 250] 0x40004800000000000088000200000000804002008a0000004a0000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 57 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 61 ≠ false
    have hv : Q7.OrbitH7.ext p d 61 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 89 ≠ false
    have hv : Q7.OrbitH7.ext p d 89 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 117 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j1.mp hpred)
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
    exact (j7.mp hpred)
