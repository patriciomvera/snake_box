import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x14b8e6)) (leaf 0x1e62ec59893)) (.fork (leaf 0xe61ac33863) (leaf 0x2402803004003004))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1f636c6985b)) (.fork (leaf 0x3485909a12c25049812) (leaf 0xf75e725a)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1e61dc39853) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x12964b276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x15787e)) (leaf 0x1822f45d8ad)) (.fork (leaf 0xf21a432849) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1422744a81d) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1b635c698c3)) (.fork (leaf 0x1021fc3b85f) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x14267d284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1706d929e)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xde1a433827) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x2023846e8d1)) (.fork (leaf 0x1722644a889) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x19e32c6384f)) (.fork (leaf 0x108177) (leaf 0xce595242))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1ea3cc71873)) (.fork (leaf 0x15e2b4558a3) (leaf 0x13766727e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x17e2bc4f83f)) (.fork (leaf 0x1da1b42682d) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1da3ac718ab)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ee35c63897)) (.fork (leaf 0x13a2344580d) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1e22c4578ad) (leaf 0x14f69728c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(pinD h 50 1 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(inc h 54 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x165ec4586)) (leaf 0x1ee2e45b8a7)) (.fork (leaf 0x1ca1b434865) (leaf 0xbe13c0f80f))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1c237c6b89f)) (.fork (leaf 0x16e27c4c897) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0x248290320340580a012804) (leaf 0x1b633c658c3)) (.fork (leaf 0xfa1d432855) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1de39c678af)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x13165b27a))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1fa2f45689d)) (.fork (leaf 0xe21b43584d) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1f23a4738c9)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1ba35462855)) (.fork (leaf 0x15224444809) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1de2bc5388f) (leaf 0x148e8a288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1538f6)) (leaf 0x1f22e45a839)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xba16c2a853))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1d639c718a3)) (.fork (leaf 0x17627c4d88b) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1c234467851)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1d62ec558a3) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1de1bc3382f) (leaf 0xb6565234))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1d638c5586b)) (.fork (leaf 0x1822844e891) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1f23646b899)) (.fork (leaf 0x16224447889) (leaf 0x12b826))) (.fork (.fork (leaf 0x10aa13) (leaf 0x2023e460881)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x149862)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(prev h 51 7 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [20, 22, 26, 2, 50, 82] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x14c868)) (leaf 0x3d05e0b51642904a034)) (.fork (leaf 0xd219431845) (leaf 0x12222408809))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1aa2744c895) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1d232463889)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x1e23bc758af)) (.fork (leaf 0x16e2a4538a3) (leaf 0x12d653278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x2b9)) (leaf 0x1822f45a8ad)) (.fork (leaf 0x1d61bc3584b) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0xca13424845) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1e636c69893)) (.fork (leaf 0x20220430841) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x1ea3545a875)) (.fork (leaf 0x1de2c45788f) (leaf 0x145683504)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x176ee65ca)) (leaf 0x1722dc4c839)) (.fork (leaf 0xee1bc33827) (leaf 0xea1942a845))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ce394718a3)) (.fork (leaf 0x1b627c4e89b) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xd259d338))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0x1f63cc71873)) (.fork (leaf 0x1d62ec568ab) (leaf 0x139e6c280))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1de1bc35867) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1de3ac718ab)) (.fork (leaf 0x1822844f89d) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1c23646b8d5)) (.fork (leaf 0x19e2bc4888f) (leaf 0x12a824))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x10ea1b)) (.fork (leaf 0x1622bc48831) (leaf 0x153ea028e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(pinD h 51 0 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(start h 4 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(prev h 56 6 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x14e86c)) (leaf 0x17e2dc4b837)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x15a29416825))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1be35c6789f)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1a233c658c7)) (.fork (leaf 0xfe1dc39837) (leaf 0xca58d240))) (.fork (.fork (leaf 0xc214426811) (leaf 0x2023c4688b1)) (.fork (leaf 0x1d22a453889) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1da1b43584d) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1f23a472869)) (.fork (leaf 0x17e27c4d897) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x13623c45883) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x14c69128a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1558fa)) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xe21a433849) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1ba2744d895) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1f61ec2d83b) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1da2c45682d) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x10e1c5)) (.fork (leaf 0x1021c436851) (leaf 0xba56d236))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1be3746d85b)) (.fork (leaf 0x340580a012223846010) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x5602c)) (.fork (leaf 0x1e62d4598a3) (leaf 0x14a8e4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 103 [104, 101, 99] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x161ebc296)) (leaf 0x1ea2f45c8b5)) (.fork (leaf 0xe619c31843) (leaf 0x11620c05803))) (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0x1f636c4d85b)) (.fork (leaf 0x16a2744a893) (leaf 0xf95eb25a)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1ae33c63847)) (.fork (leaf 0xe618c29833) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x13c8c8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x18ff1862e)) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1d61b435863) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1ba2f45089d) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1e635c698c3)) (.fork (leaf 0x2022043f879) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x17e2c4578a7) (leaf 0x143856)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1736df2a0)) (leaf 0x1722dc5a899)) (.fork (leaf 0xde19c31827) (leaf 0x17e2ec1f83b))) (.fork (.fork (leaf 0x10613d) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1de33c6388f)) (.fork (leaf 0x1021e43a859) (leaf 0x122894))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1f63dc79873)) (.fork (leaf 0x15e2b45582b) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x2023045f8b1)) (.fork (leaf 0xe21bc3382f) (leaf 0x1f63cc758e3))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1f63b47586b)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x15e2444788b) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1622bc54831) (leaf 0x14785e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 50 6 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩⟩,⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(prev h 63 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(inc h 55 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩⟩,⟨⟨(bitC h 29 0 2 (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x168eca29a)) (leaf 0x17e2dc59897)) (.fork (leaf 0xea1b432825) (leaf 0x13e25c0f817))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1ae27c4b893) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1d633c6588b)) (.fork (leaf 0xf21dc39867) (leaf 0xc8589310))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x2023c4778d1)) (.fork (leaf 0x1131a7) (leaf 0x13365f27c))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1822fc5b89f)) (.fork (leaf 0xda1ac3282d) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x101147) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1be2844f88f) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1922a444809) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1de2fc5782f) (leaf 0x149e8c288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1548f8)) (leaf 0x17a2ec5983b)) (.fork (leaf 0xf21a433865) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x3a03c0700d119832048050)) (.fork (leaf 0x1f61ec3985b) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1da2c4568a5) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ca354648c5)) (.fork (leaf 0x10a16f) (leaf 0xb8569236))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x1d632c5586b)) (.fork (leaf 0x1c22844e821) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1a224446889) (leaf 0xf15db256))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x85)) (.fork (leaf 0x16e2d459833) (leaf 0x15aeae292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(inc h 52 6 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩,⟨(up h 50 [54, 58, 18] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x164ec2582)) (leaf 0x2f05c0b51642904a034)) (.fork (leaf 0x1ca1d432863) (leaf 0xba1340e80d))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1aa2d44a815) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1b234464889)) (.fork (leaf 0xfa1d439855) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1de3ac738af)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x12f65727a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x63e)) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1d61ac3182b) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1d239c728a9)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1b235462895)) (.fork (leaf 0x14624c41803) (leaf 0x12781e))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x1f23dc738d7)) (.fork (leaf 0x17e2bc5582f) (leaf 0x146685508)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1528f4)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xda1ac2684b))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1e6394718c3)) (.fork (leaf 0x1b62744d88b) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1c2344678c9)) (.fork (leaf 0xfa1ec3583b) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1e638c698b3)) (.fork (leaf 0x1762bc5588b) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1c631461883)) (.fork (leaf 0xfe1bc3384f) (leaf 0xb4561234))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1f63ac718ab)) (.fork (leaf 0x1c22844f899) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x1b235c6a859)) (.fork (leaf 0x19e2bc4f88f) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1622b454831) (leaf 0x1566a5290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(prev h 51 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(finish h)⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x16ced229c)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1422644b889) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1a233c6584f)) (.fork (leaf 0x1ee1dc33837) (leaf 0x121812))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1ee3d479873)) (.fork (leaf 0x1722c454889) (leaf 0x13f84e))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xfa1b43282d) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1f63bc768eb)) (.fork (leaf 0x1be27c4d81f) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1b235c63897)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x14d69328a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x15687c)) (leaf 0x1762ac4d83b)) (.fork (leaf 0xf21a433829) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1da394628a5)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1021f43a83d) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1da2f45682d) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ce324638c3)) (.fork (leaf 0xea1cc31833) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x1be36c6585b)) (.fork (leaf 0x13625c49883) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xd619431843) (leaf 0x6a054)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x15e6b5294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 53 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1616bb296)) (leaf 0x1ea2d459895)) (.fork (leaf 0xd619c31823) (leaf 0x3f07c0f01c030040))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1f636c6585b)) (.fork (leaf 0x16a2644a893) (leaf 0xf85e925a)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1e61ec39863) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x16a2b452825) (leaf 0x12a64d276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x18bf102ae)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1d21a432829) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1ba2844e88d) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1b635c69893)) (.fork (leaf 0x1021fc3783f) (leaf 0x12681c))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x142e7e284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1508f0)) (leaf 0x1822e45b8b5)) (.fork (leaf 0x1ce1dc34867) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x2023846c8d1)) (.fork (leaf 0x1b22844c889) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1de33c6584f)) (.fork (leaf 0x1021e43b839) (leaf 0xcf597242))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1f63dc798d3)) (.fork (leaf 0x15e2b45588b) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x10d1bf)) (.fork (leaf 0xe21bc3582f) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1f63b4758cb)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x15a2744680d) (leaf 0x1298a2))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1822c4578a9) (leaf 0x15069928c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 50 5 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(inc h 62 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(bitC h 30 1 0 (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1686c929a)) (leaf 0x1722dc4b837)) (.fork (leaf 0xea1a432825) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1ae2dc4c897) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1d636c678cb)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0xc758730c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1de33c5786f)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x13e8cc))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1822fc5d8af)) (.fork (leaf 0xfa1b435865) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1d239c54869)) (.fork (leaf 0x14227c4d897) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x15226444809) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1de2bc5382f) (leaf 0x14968b288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x17e6f52a6)) (leaf 0x10e1b9)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x20238440861))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1e639c718a3)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1e234467851)) (.fork (leaf 0xf61cc3583b) (leaf 0x124818))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1da2b45582d) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ca324628c3)) (.fork (leaf 0x10116f) (leaf 0x11b806))) (.fork (.fork (leaf 0xa21342580d) (leaf 0x1f63ac6586b)) (.fork (leaf 0x14227448821) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1b235c4c859)) (.fork (leaf 0x14224446889) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x20238460881)) (.fork (leaf 0x16e2d459893) (leaf 0x159eac292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(inc h 52 5 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(inc h 58 7 (by decide))⟩,(bitC h 27 1 0 (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1646c1298)) (leaf 0x3d05e0b816a2c84a034)) (.fork (leaf 0x1ca1b432863) (leaf 0x15222414809))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1aa2d44e895) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1b232462889)) (.fork (leaf 0xf21d439855) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x16e2bc548a7) (leaf 0x13d84a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x2bd)) (leaf 0x1822f45689d)) (.fork (leaf 0x1d61ec35863) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ba3646a855)) (.fork (leaf 0x14622c41803) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x1f23dc798d7)) (.fork (leaf 0x15e2ac5388f) (leaf 0x145e84506)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1776e75cc)) (leaf 0x1822e45a899)) (.fork (leaf 0xde19c23827) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1d6394718c3)) (.fork (leaf 0x1b62744d893) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xfa1ec3983b) (leaf 0x123816))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x1f63cc69873)) (.fork (leaf 0x1762bc558a3) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x19631461883)) (.fork (leaf 0xfe1bc3582f) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1f63bc758ab)) (.fork (leaf 0x14227c4e821) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x108133) (leaf 0x1f23646b8d5)) (.fork (leaf 0x19e27c4788b) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x2023f4768dd)) (.fork (leaf 0x1822c4568a9) (leaf 0x148860)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 51 4 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(start h 6 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(prev h 56 7 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 3 (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x16bed029c)) (leaf 0x1ee2dc53837)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xde19c17827))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x10d197) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1de344678cb)) (.fork (leaf 0x1ee1dc39837) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x1722a452889) (leaf 0x134e6227c))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xe21b42682d) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1d239454869)) (.fork (leaf 0x1be2fc4f89b) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x19626c45883) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x2023e47b8b9)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x14ce9228a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1857032aa)) (leaf 0x1762cc4d83b)) (.fork (leaf 0x1d21c434867) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1d239462865)) (.fork (leaf 0x1ba2744d88d) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1ae35469853)) (.fork (leaf 0x1021f43d875) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x15a2944682d) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x19e324638c3)) (.fork (leaf 0x1e61dc3a873) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x16a2a4528a3) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ba36c6585b)) (.fork (leaf 0x13625449883) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xce19431823) (leaf 0x5b036)) (.fork (leaf 0x1762dc598a3) (leaf 0x15deb4294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 53 5 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 103 [104, 101, 119] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 79 [77, 95, 111] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(inc h 60 7 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1626bd296)) (leaf 0x1ea2e45a8a5)) (.fork (leaf 0xe61ac31843) (leaf 0x14620c11803))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x12e8ac)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1a232463889)) (.fork (leaf 0x1e61cc31833) (leaf 0x11e88c))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1131a5) (leaf 0x12c651278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x2b5)) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x1d61bc35863) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1d239c63867)) (.fork (leaf 0x13a2544681d) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1e635c69853)) (.fork (leaf 0x2022043c861) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x17e2c45788f) (leaf 0x144e82502)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x151872)) (leaf 0x1722dc5a839)) (.fork (leaf 0x1ce1dc33863) (leaf 0xba15426845))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1e639c728e3)) (.fork (leaf 0x13e2744d88b) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1021e434859) (leaf 0xd159b244))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1d62b4558a3) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x2023045c8a1)) (.fork (leaf 0xde1ac3384f) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1da3ac5586b)) (.fork (leaf 0x14227c4e899) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x15e27c4888f) (leaf 0xeadce252))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1822c457831) (leaf 0x152e9e28e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 50 7 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(start h 2 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1696cb29a)) (leaf 0x1ee2dc598a7)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1ae2dc4f897) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1d636c658c3)) (.fork (leaf 0xf21dc33837) (leaf 0x120890))) (.fork (.fork (leaf 0xe214426849) (leaf 0x2023c4748d1)) (.fork (leaf 0x1622a453889) (leaf 0x133e6027c))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xfa1b43582d) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x107147) (leaf 0x1f23a4728c9)) (.fork (leaf 0x17e2844f81f) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x13623445883) (leaf 0x128820))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1458da)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x181efc2a8)) (leaf 0x1f62f45d83b)) (.fork (leaf 0xd219c32829) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1da39471865)) (.fork (leaf 0x17a2844e89b) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1f61ec3585b) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1da2f4588ad) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3883906a0cc19031442044)) (.fork (leaf 0x1021c437851) (leaf 0xb956b236))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x16629c51883) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1f23646a899)) (.fork (leaf 0x1a228448889) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x87)) (.fork (leaf 0x1762d459893) (leaf 0x15b6af55c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(inc h 52 7 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(inc h 59 7 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 78 [77, 80, 94] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(prev h 48 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1656c3584)) (leaf 0x17e2e45b897)) (.fork (leaf 0xea1b434865) (leaf 0xda1341680d))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x16e2644b893) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1d236464889)) (.fork (leaf 0x1ea1d439855) (leaf 0x11f88e))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x13065927a))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1fa2f45a89d)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1e23a4738c9)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1ea3646a895)) (.fork (leaf 0x18628c41803) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1de2fc578a7) (leaf 0x1448d8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x17aeee2a4)) (leaf 0x1f22e45a899)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xf61ac2d84b))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1e63ac738e3)) (.fork (leaf 0x17627c4d893) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1a233c64851)) (.fork (leaf 0xfe1ec3985b) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x1e638c59873)) (.fork (leaf 0x1d62bc5588b) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1c631c61883)) (.fork (leaf 0xde19c2782f) (leaf 0xb5563234))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1d638c658ab)) (.fork (leaf 0x1c22844f891) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1c23646b859)) (.fork (leaf 0x12223c46889) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x10615f) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1e22c456891) (leaf 0x1576a7290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(prev h 51 6 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(inc h 57 7 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(bitC h 46 0 2 (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x16f6d729e)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xee1bc34867) (leaf 0x7e0ec1782b))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x116a2b)) (.fork (leaf 0x1b22644b889) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1de37c688cf)) (.fork (leaf 0x105177) (leaf 0xcd593242))) (.fork (.fork (leaf 0x102151) (leaf 0x1f63d479873)) (.fork (leaf 0x1d22e454889) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x1da1b43284d) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1f63b4758e3)) (.fork (leaf 0x17e27c4b81f) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ae34c63897)) (.fork (leaf 0x15a2444688b) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1822c4578ad) (leaf 0x14685c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1887092ac)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1d21a433849) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1ca31452865)) (.fork (leaf 0x1422744a88d) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1e6354698c3)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1e61d439833) (leaf 0x11d80a))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x16a2b4548a5) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1a625c49883) (leaf 0x12d82a))) (.fork (.fork (leaf 0xe619431843) (leaf 0x2102202402803004)) (.fork (leaf 0x1e62dc59893) (leaf 0x15eeb6294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(inc h 54 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(bitC h 58 0 2 (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(bitC h 39 0 0 (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(inc h 61 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x160eba296)) (leaf 0x1722d4598a5)) (.fork (leaf 0xd619c31843) (leaf 0x640a813024043084))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1b634c4d85b)) (.fork (leaf 0x13a2644a893) (leaf 0xf7de825a)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1e61dc39833) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x1da3ac5686d)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x129e4c276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1578fe)) (leaf 0x1822f45d89d)) (.fork (leaf 0x1d21a432849) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x17a2844e88d) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1021fc3785f) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1f23d4728b5)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x14267d4f8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x150870)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x1ce1bc34867) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x2023846e8a1)) (.fork (leaf 0x1722844c889) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1be33c6584f)) (.fork (leaf 0x10a177) (leaf 0xced96242))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1762bc568ab) (leaf 0x1376674cc))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x37c3f8600bf1742d84f03e)) (.fork (leaf 0xe21bc35867) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1da3ac7186b)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x15a2744888d) (leaf 0x129822))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x1fe3ec758db)) (.fork (leaf 0x1622bc56831) (leaf 0x14fe9828c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 50 4 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(pinD h 55 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(bitC h 58 0 4 (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(low h 95 [96, 93, 91, 79, 127, 31] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x14d86a)) (leaf 0x1722dc53837)) (.fork (leaf 0xea1a432845) (leaf 0xba1540e815))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1c237c6789f)) (.fork (leaf 0x1ae27c4c897) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x1d633c658c3)) (.fork (leaf 0x1ea1d432855) (leaf 0xc758723e))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1fe3bc678af)) (.fork (leaf 0x16e2bc53827) (leaf 0x13e84c))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xe21b43582d) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x1f23a4738a9)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1ea3746a855)) (.fork (leaf 0x19224444809) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x15e29c4782f) (leaf 0x148e8a512)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x17def42a6)) (leaf 0x3703e0600b916c2a04c038)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1e639c718c3)) (.fork (leaf 0x1b627c4d88b) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1e234467891)) (.fork (leaf 0xf61cc3585b) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1d62ec5588b) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1aa324628c3)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xa213425845) (leaf 0x1f63ac658ab)) (.fork (leaf 0x1c22844e891) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xee0dc19817) (leaf 0x1f23646b859)) (.fork (leaf 0x1a224447889) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x2023c460881)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1498e2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(inc h 58 6 (by decide))⟩,(low h 92 [91, 96, 84, 76, 124, 28] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 59] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x14c8e8)) (leaf 0x3d05c0b51642904a034)) (.fork (leaf 0xea1b432863) (leaf 0x1322240c809))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1aa2d44c895) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1a232462889)) (.fork (leaf 0xf21d439865) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1e23bc678af)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x12de54278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x2bb)) (leaf 0x1822f45a89d)) (.fork (leaf 0x1d61bc3582b) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1ba2744681d) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x12622c41803) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1622bc4782f) (leaf 0x145e84286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x1776e72a2)) (leaf 0x1822e45a8a9)) (.fork (leaf 0x1ce1dc37867) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1762744d893) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xfa1ec3985b) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x108153) (leaf 0x1f63cc698b3)) (.fork (leaf 0x1d62b45588b) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x18e31461883)) (.fork (leaf 0xfe1bc3584f) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1c22844f89d) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x2642c8390360680cc11012) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x15e27c4788b) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1e22c457831) (leaf 0x1546a128e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(pinD h 51 1 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(start h 5 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(inc h 56 7 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(bitC h 40 0 3 (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 25 [26, 27, 17, 9, 57, 89] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x14e8ec)) (leaf 0x16e29c4b837)) (.fork (leaf 0x390360680ca18822024) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1be35c6785f)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1be344678cb)) (.fork (leaf 0xee1cc33837) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1622a452889) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x17e2ec5789f)) (.fork (leaf 0xe21b43284d) (leaf 0x1f63ac6d8cb))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1d239464869)) (.fork (leaf 0x1be27c4d88f) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1b235c698c7)) (.fork (leaf 0x15623c45883) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1ee35c5b877)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x14c691520)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x184f022aa)) (leaf 0x1762cc5583b)) (.fork (leaf 0xe21a433829) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1d2394628a5)) (.fork (leaf 0x13a26c4a81d) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ae35469893)) (.fork (leaf 0x102a03) (leaf 0x12581a))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1da2b45288d) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1151c5)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x15a2a4528a3) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ba36c6985b)) (.fork (leaf 0x12e25449883) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xce19431843) (leaf 0x5a034)) (.fork (leaf 0x1e62d459893) (leaf 0x15d6b3294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 103 [104, 101, 111] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(inc h 60 6 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(bitC h 33 1 4 (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x161ebc576)) (leaf 0x1722d452895)) (.fork (leaf 0xe619c31823) (leaf 0x12620c09803))) (.fork (.fork (leaf 0x102139) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1aa2744a893) (leaf 0x12e82c)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x19231c62889)) (.fork (leaf 0x1e61cc31853) (leaf 0x11e80c))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0x1161ed)) (.fork (leaf 0x10e1a5) (leaf 0x12be50278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x2b3)) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1d61b43582b) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0xca13422843) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1ba2844e81d) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1e635c69893)) (.fork (leaf 0x2022043e879) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1622bc5382f) (leaf 0x144e82286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x173ee02a0)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0x1ce1bc33863) (leaf 0x20230440841))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1d639c728e3)) (.fork (leaf 0x13e2744d893) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1021e43a839) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x1762b4558a3) (leaf 0x1386694d0))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x2023045c8b1)) (.fork (leaf 0xfe1bc35867) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1da3ac6586b)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x19e2444788b) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x1f63cc7587b)) (.fork (leaf 0x1822c457891) (leaf 0x1478de)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(prev h 50 6 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(start h 1 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(inc h 55 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x168eca592)) (leaf 0x1ee2fc5b8b3)) (.fork (leaf 0x1ca1d432845) (leaf 0x1422741081d))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1be36c6789f)) (.fork (leaf 0x1ae2dc4b893) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1d633c6584b)) (.fork (leaf 0xf21dc39837) (leaf 0x120810))) (.fork (.fork (leaf 0xc214426849) (leaf 0x2023c4768d1)) (.fork (leaf 0x15229c52889) (leaf 0x13365f4bc))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1822fc5789f)) (.fork (leaf 0xfa1b43584d) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x105147) (leaf 0x1e23a472869)) (.fork (leaf 0x1be2fc5089f) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x11e23445883) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1de2bc4782f) (leaf 0x149e8c516)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1816fb2a8)) (leaf 0x17a2ec4d83b)) (.fork (leaf 0xd219c32849) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1e63ac71863)) (.fork (leaf 0x1422744d895) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x10e1d1)) (.fork (leaf 0xf61ac2d83b) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1622b45282d) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ca35462845)) (.fork (leaf 0x1021c437869) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x14e29451883) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1b235464859)) (.fork (leaf 0x16228448889) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1021842c821) (leaf 0x7)) (.fork (leaf 0x1762d4598a3) (leaf 0x15b6af292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(prev h 52 6 (by decide))⟩,(up h 91 [89, 95, 123] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(inc h 59 6 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(bitC h 39 1 0 (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1656c3298)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0x1ca19431845) (leaf 0x13a2340e80d))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1ba3544e85d)) (.fork (leaf 0x13e2644b893) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1d234464889)) (.fork (leaf 0xea1cc32855) (leaf 0x11f80e))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x16e2bc538a3) (leaf 0x12fe5827a))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x17a2d45683d)) (.fork (leaf 0x1d61ac2582b) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1d239c72869)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x15e0c41782b) (leaf 0x1b235462855)) (.fork (leaf 0x18624c41803) (leaf 0x12789e))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x15e2ac4782f) (leaf 0x144858)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x17a6ed2a4)) (leaf 0x1722d454839)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xbe16c2784b))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1e6394718a3)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1e2344678c9)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x1e638c69873)) (.fork (leaf 0x1d62ec578ab) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1a631c61883)) (.fork (leaf 0xfe1bc3382f) (leaf 0xb4d62234))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1822844f891) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x1c23646b899)) (.fork (leaf 0x19e2bc4780f) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1822c456891) (leaf 0x156ea6290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 51 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 94 [90, 86, 30] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 87] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(inc h 57 6 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x14f8ee)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xee1a433863) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1722644b889) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1de344678c7)) (.fork (leaf 0x2ec3d83f0780ee1c82b036) (leaf 0x121892))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0x1f63d4798d3)) (.fork (leaf 0x1d22c454889) (leaf 0x13666527e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xda1942682d) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1de3b47586b)) (.fork (leaf 0x17e27c4b88f) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1ee3646b897)) (.fork (leaf 0x13a2444688b) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1622bc568a9) (leaf 0x14d693524)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1568fc)) (leaf 0x1f62ec4d83b)) (.fork (leaf 0x1d21e434867) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1da39462865)) (.fork (leaf 0x1ba2744d81d) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1b635469893)) (.fork (leaf 0x1021f43685d) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1e61d439853) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x1f637c6d85b)) (.fork (leaf 0x16625c49883) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xd619431823) (leaf 0x72064)) (.fork (leaf 0x1e62dc598a3) (leaf 0x15e6b5568)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(pinD h 54 1 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(low h 59 [60, 57, 63, 43, 27, 123] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1616bb574)) (leaf 0x17a2e45a8a5)) (.fork (leaf 0x1c61ac33863) (leaf 0x7f0fc1f03c0700c0))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1aa2644a893) (leaf 0xf8dea25a)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1e61ec39853) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1da3945686d)) (.fork (leaf 0x1ca2d452825) (leaf 0x13c848))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x18c7112ae)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x1d61bc3686b) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1422744681d) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1b635c69853)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x142e7e4fa)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x172ede2a0)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xd219c23827) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x202384688a1)) (.fork (leaf 0x1b22e44c889) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x19e32c4784f)) (.fork (leaf 0x1021e43a869) (leaf 0x122814))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1f63dc798b3)) (.fork (leaf 0x1d62bc568ab) (leaf 0x137e684ce))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x2023045f8b9)) (.fork (leaf 0xe21bc3384f) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1f63b4758ab)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x13e2444788b) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x1f63cc758db)) (.fork (leaf 0x1e22c4578a9) (leaf 0x150e9a28c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(prev h 50 5 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(inc h 62 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(inc h 55 5 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1686c9590)) (leaf 0x1ee2e45b837)) (.fork (leaf 0x1ca1a432845) (leaf 0x7e0dc0f817))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x16e27c4b893) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1b633c6588b)) (.fork (leaf 0x102175) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x114a27)) (.fork (leaf 0x10d1a7) (leaf 0x132e5e27c))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1822fc5b8af)) (.fork (leaf 0xda1ac3284d) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x1e23a4728c9)) (.fork (leaf 0x14227c4b88f) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x19226444809) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x17e2bc4782f) (leaf 0x14968b514)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x154878)) (leaf 0x1141b9)) (.fork (leaf 0xe21a433865) (leaf 0xd219c32863))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1b62ec4d893) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1a233c48851)) (.fork (leaf 0xf61cc2d83b) (leaf 0x124898))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1622b45288d) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ca354628c3)) (.fork (leaf 0x108a0f) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1822844e821) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1c23646a899)) (.fork (leaf 0x16224446889) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1021842e821) (leaf 0x5)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x15a6ad292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(prev h 52 5 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(conC h 9 (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(pinD h 59 0 (by decide))⟩,(bitC h 27 1 3 (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x164ec2298)) (leaf 0x3d05e0b816a2c852034)) (.fork (leaf 0xea19431845) (leaf 0x19222424809))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1c23746a89d)) (.fork (leaf 0x16a2744a815) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1d232462889)) (.fork (leaf 0xfa1d439865) (leaf 0xc4581300))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x13d8ca))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x2bf)) (leaf 0x17a2d45689d)) (.fork (leaf 0x1d61ac3184b) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1d239c728c9)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x18622c41803) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x1f23dc798b7)) (.fork (leaf 0x17e2bc5588f) (leaf 0x146685286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x152874)) (leaf 0x1822e45a839)) (.fork (leaf 0x1ce1bc33827) (leaf 0xba16c2684b))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1d6394718a3)) (.fork (leaf 0x1762744d88b) (leaf 0x132834)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xfa1ec3585b) (leaf 0x123896))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x1f63cc59873)) (.fork (leaf 0x1d62bc558a3) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1a631461883)) (.fork (leaf 0xde1ac2782f) (leaf 0x11a804))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1822844f899) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x10a133) (leaf 0x1b235c6a899)) (.fork (leaf 0x19e2bc4788b) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x2023f4768bd)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1488e0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 51 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(start h 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 4 (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x16c6d129c)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xee19c1b827))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1be35c4f85f)) (.fork (leaf 0x13225c4a889) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1a233c6588f)) (.fork (leaf 0xfe1dc33837) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x1d22a452889) (leaf 0x134e624c2))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x17e2dc5789f)) (.fork (leaf 0xfa1b43284d) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1de3b4758e3)) (.fork (leaf 0x17e27c4d81f) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1962ac45883) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x2023e47a8d9)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x14ce92522)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x185703604)) (leaf 0x1f62ec5983b)) (.fork (leaf 0xf21a433849) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ea3b472865)) (.fork (leaf 0x13a26c4681d) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1b6354698c3)) (.fork (leaf 0x1021f43a85d) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1da2b45282d) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1ae324638c3)) (.fork (leaf 0x1e61ec3a873) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x16a2b4528a3) (leaf 0x126e4648a)))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1a625449883) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x6604c)) (.fork (leaf 0x1762dc59893) (leaf 0x15deb4566)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 53 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(prev h 60 7 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1626bd578)) (leaf 0x3d05e0b816a2904a034)) (.fork (leaf 0xe61ac31823) (leaf 0x18620c21803))) (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x1c23746d89d)) (.fork (leaf 0x16a2744c895) (leaf 0xfadee25c)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1b232463889)) (.fork (leaf 0x1e61cc29833) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1e23bc758cf)) (.fork (leaf 0x15e2a4538a3) (leaf 0x12ce52278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x2b7)) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x1d61ec3786b) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1ee39c53867)) (.fork (leaf 0x1ba2744a81d) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1e636c698c3)) (.fork (leaf 0x20220438841) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0x1ea3945a875)) (.fork (leaf 0x17e2c45782f) (leaf 0x145683286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x176ee62a2)) (leaf 0x1722dc54839)) (.fork (leaf 0x1ce19c31827) (leaf 0xda19426845))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1ce394718c3)) (.fork (leaf 0x17627c4e89b) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1021e42c839) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1762b45588b) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x202304588a1)) (.fork (leaf 0xde1ac3382f) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1de3ac718cb)) (.fork (leaf 0x14227c4e891) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x19e27c4888f) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1e22c457891) (leaf 0x15369f28e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(prev h 50 7 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 21] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(start h 3 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(inc h 56 6 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1696cb594)) (leaf 0x17e2dc53837)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xda19416825))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1ae27c4b817) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1d636c6588b)) (.fork (leaf 0xfe1dc39867) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x2023c4748b1)) (.fork (leaf 0x1722a453889) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xda1ac2682d) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1f23a4728a9)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x19623445883) (leaf 0x1288a0))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x14be9028a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x15587a)) (leaf 0x1f62fc5d8b3)) (.fork (leaf 0x1d21a433865) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1ba2844e89b) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ae354698c3)) (.fork (leaf 0x1f61ec3583b) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1622b44682d) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x388390660c818a30842044)) (.fork (leaf 0x1021c437831) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1c629c51883) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1b23544c859)) (.fork (leaf 0x1a22c448889) (leaf 0x12c828))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x4f01e)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x14a864)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(prev h 52 7 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x165ec4298)) (leaf 0x17e2e45b837)) (.fork (leaf 0xda1a432825) (leaf 0x7e0bc0f80f))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1ae2644b893) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xf21d432855) (leaf 0xc658523e))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1de3ac678af)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x130e5a27a))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x17a2d44e83d)) (.fork (leaf 0xe21b435865) (leaf 0x1f63ac5d8ab))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1e23a4738a9)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1b23544a855)) (.fork (leaf 0x13224444809) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x17e2bc5382f) (leaf 0x148689288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x153876)) (leaf 0x1722d44c839)) (.fork (leaf 0x398370680ce18823026) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1d639c718c3)) (.fork (leaf 0x1b627c4d893) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1c234467891)) (.fork (leaf 0xfe1ec3585b) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1d62bc5582b) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1a632c61883)) (.fork (leaf 0x1de1bc3384f) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1d638c6586b)) (.fork (leaf 0x1422744c821) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1b235c64859)) (.fork (leaf 0x14224447889) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x10915f) (leaf 0x2023fc60881)) (.fork (leaf 0x1622b448831) (leaf 0x157ea8290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 51 7 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x16fed829e)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xde1a433847) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x2023846e8d9)) (.fork (leaf 0x1422644a889) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1be3446788f)) (.fork (leaf 0x106a0b) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x136e664ca))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xfa1b42682d) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1da3ac718cb)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ee37c6b897)) (.fork (leaf 0x15a2744688b) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1622bc56891) (leaf 0x1468dc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x188f0a2ac)) (leaf 0x1822f45d8b5)) (.fork (leaf 0x1d21a433829) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1ba2844e895) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1e635469893)) (.fork (leaf 0x1021fc3d85f) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1e61ec3b873) (leaf 0x11d88a))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1b634c6585b)) (.fork (leaf 0x1a626c49883) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xe619431823) (leaf 0x610a212422843084)) (.fork (leaf 0x1e62ec598a3) (leaf 0x15eeb656a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 54 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(inc h 61 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (ReplayFast.packedGroup 6 0x8fe5ce8b93180d089e45b88b3118207dc5fa42258d8a31dc36341d197ea07445f988471081083e5d1820e844728ec2ec81fe8443192c300421f8dfe03f210ec1f11385086e47d89ca84331ef43da421795e2332457742158f7a1f04603421192aa31ec4a9420f920e270a106c9e1180d081e833810d20d107fe0ff8bee840b20043ff80f883e3262c0f8420397822f720ffc6bf19121b020fec7fd0ff603e20fdc90101f107e604280f883ef071411441f58e8e2bda0f8c98901f107b604f80b301f907a634c8c890d2d079e3be8c990ef507965ca8b9f180d078e480894a836f06dc5fc41e1931e03e204bc0970c622fd20efc2c9058603da068c9c301a227220eec1030fe21bdc37841db827211620ecc7d50fb606ca0ebc1030dee1d3437841d5920a270a0e9c9cb195e27220e5cba312e2270a0e4cb67197a2d8a0dfc565039a05c411441b393a606ca0deca11141a301a0ddc3b9073e06e61a5834d01ed06de0d489ab0367275c07e41b18f6e32543d841af92de25cc07c41ad97ea07d461b81f083532fe44d380d91355069e0d181a586860cfc07b41a3859e053a0d0c349068e03da0cfc321064e03ea0ced089213105160a28ee4833705147714199828a3b820cbc1451dbd045608a8dfa832b04546fc4193822a37da0c8c1151be9063e08a8df28247048c6f6418d824637aa0c5c1231bd106160918de68307048c6f241298252373a0c0c1291b9905fe0948dca82fb04a46e441798252371a0bbc00b1b7d04b60968d6e82eb04b46b6416f825a35aa0b3c12d1ad1047e08f8d4e824b049469f4163824a34f2093c1271a61046e0938d2e822f348408b811b1a25058608b8d0e81332fac04c415b91d62fea0a8cb7d0c2a206a0a7c3b1073d05363db8c7b0f69052e38b87b482931eec37e8782828f1b6c36e8c06803f007c07b41459db2000476d41439ba21c146e9414197ea098c3908838827f020c03e413d94ce29a407c413b978e2baa09ac78318ea1e02099cd471a9204be30b8bf28253370c0818dc4824737846f181218e4604ec5fa411d9ba230c46e941199bfa37fc3a441159bde041c6f841139b5e36b46158d84801735cc005812b025a36a40898d5f1ade35fc005812d023e36a40898dab1b22364c6c28d7b1ada04bc6ae41139b3636646aa8c291aad002e0998135025a35c40958d630252354c0928d450246045408c811d0242044c0059097212a3352005c00b19c5044e0898cf08243048467d411d823a342208cc1191a31045608a8d288247048c69b41359ae6360a099c12d0256047c6ca8d971b0a35cc6bf8d6f1ac204be6a78d47184a352208bc11719fa03fc67f4117822e3402096cd65020a359a095c11f0252354208fc12b025a047c08d81171a46349468e8d111a263434680805d19fd04b60938d32825704946a041298252049c0918d34825304946a141279a56000c69641259a72040469d4123822a047c69341158232045468b4119823a0464683411d8242047467c41218242048c84a909319a5048e0058ce08243044c677411f822a046c68a4115823204546824119823a046467b411d823a047c849909119a1047e0058cde823b044c676411b822a045c68141158232045467a41198232046c848908f199d046e0058cdc8233044c6754117822a33cc08b8119211a422c66541198016336208bc11319cd045608a8117211e423466641178016336a08acce902272fac672400b97ce335a004c00918e6002a087c00918e2002a086c00918de002a085c00918da002a084c00918ca002a003c0091896002a002c005182e001a083c005182a001a082c0051826001a001c0051822001a000c001181e000a081c001181a000a080c0011816000a07fc0011812000a07ecbed17d2300a07dcbeb17ce300207ccbe917da2ffa07bcbe717d62ff207acbd7001503ce5da800a81e32cc400540ef948e002a076c91d000d039e48d800681bb246400340db922e001a06cc915000d0356489800681a7244400340d1921e001a067c90d000d032e4858006818f237c00140c591ae000a061c8d5000503064698002817f233c00540bd9196002a05dc73d000d02e639d8006816f1ce400340b58e6e001a059c735000d02c63998006815f1cc400340ad8e5e001a055c72d000d02a63958006814f1bbc00140a58dd6000a051c647000d02863228006813f190c003409b8c82001a047c63f000d023631e8006811718ec00340898c72001a043c637000d02162ff8002810317ec001407b8bee000a03cc5ef000d01de2f6800680eb17ac00340738bd2001a038c5e7000d01be2f2800680db178c003406b8bc2001a034c5df000d019e2ee800680cb16d400140638b62000a030c5af0005017e2d6800280bb16ac001405b800e16a40024059800e169c0024057800e16940024053800e168c002404d800e16840024049800e167c00240478006167400040458006166c000404380061664000403d8006165c000403b8006165400040398006164c000403180121644005402d80121634005402b8b060022014c4eb0011009e1418000804b0a04000402384f20002010c14d0009007e0868000803b0424000401b80f2000200cc02d0001005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x60e08c8e0e82f336cc0994119833a04640c781831baa36c40bc4119823238020cecd9d033735d46c3411b9a1a046a0bacd0b023504b60cd812d02ea41fa096c12d210d066e0ce819b02ea41f20cdc12d2109042e0859041061e40e2085c10b209506660cc903f061e40da0ccc10b2091065e0cb83111fa5065e1238fde8327064c1888fd08327091c7ee4005832600141858f04800b00147894193862a3c820c8c19103260c2c7814193800a3c420c8c3151e3d062e0c5819106163c020c8c0051e1d062e18a8f1c830b06140c5830b1dfd062e0028f0c830b0c5478d4145828a061419e8ec8830b0c5c76b417d833605f419e8ec682fb0c5c76a41678332059c19e8ec482cf0c5c7694163832e058c19e8ec282c70c5c768416182c2064c0938dd90315058608c8e04826704cc0c8818502fa375a099c1191c05046e0b383050266058c08d816106310f6652d86fb0fe20e321ebc15f06550bfe3dd82fe85070f641eb828287b327c41d143018f7e0c02160c10105810b3607f82cc8407289451983a48013002410143d397462e9c5d481db17e9088e1118bee83a307140e843cd95f62c34578414184ae05021e3c69b18fe1a821e2c22b187a08ba1dfcbf31032320440b40998036025c04c40e38c26041442e89ed0c91037e06f80e283bb29940ee43bd907e2fd21d9c83b17e90ebe40a8bf28757204c5f943a7907a2fd21cdc83917e9001e00388d086d30da45fc439980022382086c10d17710e5e0828648872b26b45fc439393522fe2142c00105090e464d58bf88223000c2f8410982122922081c10302210dbe1b78bf880fb040403e42ed85da2fda1c7c0ff005d0bae1758bf6871b040c37841ef83de2fd20f9c1f317e90bd617a8bf685e70bcc5fb438b950a2fea1c4ca8717f50e1e5448bfa821f043c5ec438580122f721c0c81117e50dfe53f8bfa86fb1b145f7437b820218021bcc6c917dd0dde35f8bee86eb1b1c5f743738d822fba1b8c6c317dd05fe004858682df1c6c5fa404180822fda093c17f02de36dc0898dad1b5e36e436a8d9b1b3e36246b9812682df05bc1b8816f1ae6049c6c58d7502ce0c14099816302360c640b08d0b183634321b8cd851b1235cc093436d84ae08d21b5cf9b04e23e721b3c8870c2a1a721b2c90703950d8e71887c31c6503860708bee82971eec0a54361836202ac3df80fc86bf279c4f68c0686330c6468f430d861a41721aec30d20b505be0b78da4826704cc6a54305860a35621adcb0d15e50d5e16782d3163e2baa1aacbf30c260d4e5f9884910290d46741884d1d090d267cd89d91f390cf675f825b1d790cee7488e931d063a1473b8c471cdd0ce641b8bf4866f04e423042f197ee0bd460c82f0866b2bfc17b43338ace08d2198c3a318ae0e72197cb1f05162baa196c9d513a2301a131c74d0ea603e212dc25b04c62fd445e8bee865708ec115431f839e073407b431d8e421eb20bbc37d13b22fe2095c7610ec603e2094c0ff0b71048e3ae875701f1047e5f988191922205208ecbf316f61bec408411597ea1c64423883a8017047418e8115024604946ef8129001635cc08f8d7b02ee044c6c6400b82ee044c0958d911b4e002c6e0431d8232382208ece1d1c360c74705811c863b04946ed818d032a060608c8e06824b060418e816f1b4e04940958d92863b36f40b78da31b32366c6dd8daf185a36b20b7c1251b1e35cc093c1171aed049608b811f1af9045e0b7831d063e04940938319022d0c7e0998d4c863b0c146ad43199a36176c68e43179d96001c76640059e0e0014784431597ee3c541698f1686230c445f78fc907ae3f2a188cfc9146e3f2a187cbfb20622c1c819430d97f64164152905682eb41e4087907a825b420400490828257047c6c0812d060a04ac6af411f82ea0c34099811e861b0c146ae430b9df2242477d41eb83d62fd2184cbf316f60c1e3818810860b355404b8d568603170c3c242ff8e2e1eca17ec95905cd0bee5dd8b0115d90be65f9870317e62dec44d881685ef2bcc6588aec85df183c40d42e9902e2fca173c95f01f90b9652982e395fe2bc216cc2a905710b3632685bf0b710b064bf860b0c010afe0908097106607aa15ecbef05420aee325864d01f10ae6492892b073d0ade808847520250ad63d880ab00f203f2159cbfb150a32a454342b197de023405086c0855f203c5f940ab8f5a02ac3d842ad974629745af42ab94aa295c07c42a987722fda153c0a901621eba152cb8f17e50a865f786c304fe0a6e36780fc85330f441d0429596f229345b442938ad60e82148c4a109563012146c1c102e215ac12b82288517248c49480f8850728dc5f7428197f226ac65489ac84ff2fbc36180890d7d09f61158235189221f213dc9a717f109e65408bfa84ef2fd4287850103d509d63ee87db180d07864c881e084e71ed463b87b284e327944ef80fc84df2a745508c0684db298452f80f884d738dc72642698da21b4c11f4267974626244828265939a32144e340e381c62fba130c9af17f1097e4e68c871395042e821810b2089094e621822a84a309540fb421d920e2e8c10e40e581ca2fba06fcbef184e037a126c3a118c20e7204bc0970c5e2fba124cf711f09091e7ea81091fad090e8318242848b21045fa4207840e41b2121c20720d507763a0871d03b9) (ReplayFast.packedGroup 6 0x197c313837a89e3097424144d382ba134a277c15f09db133424e44eb899a1162273c24108f20e02270cab5156603f226fc16b02da2bb226dcba514ba2daa26bc0f90246198c2e9812889ab197c33180f881bb037406789c483af03e4136871f03ad0a162eb8284885710ac5fa44d380a200ca151cbc714a62daa142c28509820a8c58f894a806700cc1c7405f80d601d41b9405d80be01741bb437d86fa01a41bb44d1974e11d2216cbf50c4210b20adcbf902b6185413d44c598fe0982202c4c518fa1012265cbef01fa173c15044c9963e1764091840e898f133c24e440597e6211c20244c597e6211c38082e889872c7c2ec894a88cf03e4091870f08cd02ce1c080b3075d130614f8284878713041e18bf68983286c5fc44bf806e0e3a03bc07700e61a5a25ecbef0c5a07fa25dc0ad0f5d12e636c86d7180d11be043846e896f1eec38a814c88332fd45d28418812314cc288407f812201fa229c25508a5027e045809f06e5127e5cf849e89531eec07e408d938611344e6808d01f9128e3de87b089332e9c21dc62d13850eae16882cb09290be64718398810f023c043837282672fcc4248613022f2fcc1d58c8d075d044e08b81130265088e5fd8a530446090411d847917e62dec57f82f9083e036c1c480bb01fa1d1c221422389522fec24c83c504561d7c21a8b1f045e0e8c111825708762dec5f9422394662fbc2ec840f0c46088a23cc70317e511b637e8151912e05420dace31036a38ca21dcbf5095210d41d18a33073e12645d3847917ee0b3c23684b917ea2e9c21d84b717ea2e9c23683c504760904251443b97ea2e9c2368a3308f2113407e84bb02da08a412e8bef0c5a173c21d848489770b945fd44b98e8e2c7c207844d0ba203f225ac4410efd128e5fd8aff096911b65fa846d078a1d1c58f84a288f311e45fa44b795aa2b445b544b597e62fec52982f90e06212406d844301f912ce0d9826503a623fc31180fc895b18a407c4467827a119a230c45d18a61182255c9d70c462722254c3b917ed10f621e8780894f396473044a5969a2d2457544a397ea1c541de80b70f69028e12e822c8137028c04d8390893f2c6c004449b85ba0b5c07b449997ee0ee4227839f05a20b2c24a8bf317ea2e9c23a8b7b17f512560e081c301ed093e127822c890b253c6558950890708ec0a9822c88db2fcc423846c89033dd47be44798c4a272405183a688ef241c4e6808d138511d65b28cc916c511ce3908b19063a01ac3da4465908a1192238c5d917dd11be158839088332fd4423841888db2fcc12082e90df911ae1c680f888d302d4174446781f21bd41c644659096301a22dcf931f4901fe03f807c856b014c024806d0569115e77382971dd1115612e845382d608a2228c06f00ce0dca227c3b9073e0b44165831e889b23ec4e680dd12a9112e22381b31391112612b81f6888f321c3128428888b0ed41cf44438efa01c43c1444195f62c04603443f84c62bb221ecc8d0efd05de0bb80fa887701b403b837283a307145fa8421190e074221cc84901f910de4248396886b0e8c62d839e886710bc65584318ba22c7c4a8442f8ba22c7c4a7442d90920e9a215c8490c4a0e9a213cbef1462109a214c1b301fa23ec4e6442797de18b42ec8376884b0ed41d14423845230ec117442197ea1c5442383bc86e30de4642837083a307140e88bf48497185444b8698847308e4125822e83a31c540e8441f8702026c174441d97f61c0c5838388852f056c14b8bf885cf0b9c42d885f08390b9e42b885f10c2216c1738c06883b258c07e441b97ee12bc01f82ec88331c641de4417910a1d0c43e441589a213344a544138eb21d5407c441196261f043d8440f9296253c06782b4881b0284051800688171d6c58f8aea880f1844366869c81b70e2406d8278880b1c041d54403910a1d4443e43ff952e2a6407e43fd96f62d821fdc75115fe2bda152c2a517f50cd63a8833487f32de45298b6087ef19741bd43f585be0b8407b43f394b2296c07c43f18fce2fca1f7ca5907db24041cc43e19e523cf20c2cf291e85058e0b1818487bf3a2474e43db9cba39ca188ce5d1cf1046608c8e28861b384471441df8232388a0d0ce111c45060e08c81831c4904fe0808013034204fa08cc1790232384a017c00f001a03fc02881df005d088651983da8417262c30481010fe618a4110419d87c20f7a04ec3e10139066e2b9820a822f045c1884133822e367c099819d1b6905e608b817903363682085c10b06190c16182830c87d7403c80f43e9a01a407a1f3cfeb1ff9065e7dc819687cb3e5c7d543e39f2e3ea21eecf4b1ebd0d767a58f60828b3aa40a2433d9d023a5218cce811d2d0c5e72a8e688017002c72243158016390a188cd9f02f1045e18881171af10c466ba8d8a825b41c40964195a0de04b20c6d07120e906068379074824b04947164161824a38aa005c125001638ba093c1611c2904961888181032a063409381251bb90c460b08e18861f058470b412da0e604b2103d065040d0c36829830c8617413c1ae410ba05e042a182d02d021506668158198848f40a40cc41979f8e065a0c9cfc5032506467e1819106223f3a0c8c2471fb5001677a8004831f3bcc0c8418b9de2062a0c2ceed0309051675d814482fb3ae40be41679d6e059a0b1ceb302c5))) (q (q (ReplayFast.packedGroup 6 0x11f623e847f01f5163e2e8858e8c5f148c5f945eb91f6274c12f45818bb222cc0554427888616043c1416f884e22dc5f7414d84b617ac0b7814c896312c45fb461f8e0a2fca30ec4ab0851186e2e887bf0f6115262a48bf88ba712a43818134882f2f343f784168a9315240db431d8ba60c722eecbf913a61772070c03b00861d0437c871b0c05024e04980e08c332dac30bc7f10fe603e2305c2b50865136e3f384da8c1326345af44bd97f62bfa203c4bd18ea101a22bceaf07de3ab2092c457024a181c7134125824a38fa303ce311c66310470f460597e62dec1c0460387e611aa300c5630bff0d04222437f86fe32fc13c45fd8ad609320edc53303b517ee32e866101f117e6529820516d50dee305837a8bef270c65a89c48beb2814169839e8be728cc1ce45f195ea326c57545ef97e62df43f381168b472fcc5be88970fe2168a2f6c23b04a517ae12d825708e21ec2129c253045917a61c883bb87762fda2f3c0b301f9179609187ac874f096c12a83a68bc72c7c0fa420d93b608322f0cb1909521d1c3dc45df8f761bfc3c145dd91d2065a166c03d0599173e145854e8b93028434b43b7876e301228fc51d0a3d0c7645b831c897b1844366869e887f2fbc51884bc859b098c166433d95fe10fa18cc33d06323a0c7428e7b1cde311c73645c797f62dec13c453197e62dec20f44fd838a13f20c5cb61194e2da20b3c1670315115e0928e40823714c47fd40058236115c0028f368b83046c79945bd82363cc22cdcbb30a722fd21f7c89f17e5030606083ee8afb0aac2cd451f808a15f2281c50317f50c5618a8bfa898b193c28f41d1838e0742004cb1d001111e625784c4848308ec12084790f0516e611d824108f21df2202c40517e5113e622844e8a9b26241f743f78fda18341fb43378a660cda09fc00d027d075e02381d685131024144447b8ba6153215bd01120260adc23d449f945e127a186c143061916de47389b08b1b16345fa433986722fd22dac25717e916ce3f987f10b6324bc49680f88b5f2e8c5b445ad946628941d145ab97f62de406d45a996fa2d922d3cba716c916963f78b608b471bdc1c045a197e6185444b830883273ed40c9459f8bb21eb22cec055071d166e07c81230e361f8c1c6459992e22df42cbc7e709a116564b88ba71391151e4b885468b27171417645918b7e10da1c6c6fb071914ae2e9852a86470c8c17a44c989862404264458f8f7e1eca2c6c2570359162e5c5810e8b1301d403487b68b0f23fc23980fc8b0b096c2114547827a151a2adc1c50121151e5be87e70a8d15660eb80f88a6b2fcc2ac838087cf156c5fd438387a20ea20ebc04300761f8c0eb419183220f9a072c38306922fe2070cbef01c23084072418f9f4214d47d8818e89531efc25445839342268c13c4581817203f21c1cf9b07063e722bfcb87021d15f615588e7073115ee7a68c5f1e9d15e6334866704d915de5f78a2b06ed15d651585739426282a2b4c3a719260eca161c6550c121f94161455f82b2057407b455d82462baa2adc70315fe09e22accca1055d0b4e1698bf6801322fc00445578f761c543da455597e6211c08b43479302261407c42c3930a18ac1bd4289868e0a2416184c08aa32fec5bd850285ab05cc00682d5006a154219dce93067639b473b455397e62df430982ae844b08945f7429597460a522a8c38f01ed153e2eb87450b7e04a223dc47b180915363a282cc8a9714c47fc45498c2203f22a3cba716d50a5e30588e701f1037e14b8bf68097012c06f45458fde2df45b545438fde2fca2a0c905073114fe5fa81f3184e07ba0f0c1e116d507e60fc8bf28a772e9c29d453d949a2e8c5b5453b82062fd20fcc7ef0611068e2b181a2818f019406381f889f73ce47ac8f2507c113de1da83450869071e27d81c717e9128e45584a285371b3414d44f596f62fea262cbfb0e062c1c3be44378e062bfc3be44179166105a18bc1a508890bae5fb82eb18b20bca187c43701f9056e5fc8b7d02b5065e5fc84c50725064627a8196831f13d40c8414382860c3a0b1c45702c5062e22b818a8237115c0c741198236050c08c4125828604920efc11b0286077a0c1c1430236060a0bcc143023605e2089c1430236044a182c00b062d05d60ba8304821705d4085419982ea0662123c175048d0f9e27b83e6832713d40c9453589ee3f9a298c4f71fd114be329865701f104de32986570279040e09b81028a3f221c28f452d82ca05a407b452b8c9a1d74094452782e205cc07b45258676395c730451b8602170c3df851a8a47217c42d80fc8a43212408f451f91661d6c43e451d92fa25fc07c451b991e1dfa28bc5d91642252a1e2c57117920f12165c2cb05a203da289c7f9174e2d7a286c625138d10c658f82b50861142e0ac832a88172f2420545099b5e1b546d645058ad6068a281ca4d07fe0e2218ac3f3062a03e2118c255046113fe2df88970ef913f612b822e86470c8c1928c048737289450542338fce1fbc5fa81c704aa08ca19cc39b19420ce227dc7e917e513e64428bf2862b2fec5bc816191ce09e2093ca33144a0932005c143062a058470f81b5024e002a0b0c161001506d60da8e0a89ef3f845358fe28287050c5f94175963e40ea08dc11b0b8a05d222bc45717ed13d67df83c31f79049e093812489e7) (ReplayFast.packedGroup 6 0x18f411682850a76096c336807100d1018e24784910926010c0428bfb16f2047c1518a5316d62b9408e86ad17e6185420280c10166121c592835500c608ec095825b045206fc28786bb0a7601bc21480d50865018e5f98a53091a1244249848f045618f4116828504b6018a095c12b146632ac09386b9086206da095c0710851047e5d38042823b123c249848d090e124426340c1891e124c2468487092213b2059cb7914a62f245d38b6a810b1f9c5f9404397f6010c2d0408187960eb41d0406f97ee0ec435281a680872fd45f98bfb0a861fc43f98bef00860aec326828b1202147a021c043091e071c211825b09262fd41298bf30bca150c5f787f30fe218541f785ed17f62de4529848709222c9434c86cd0d9e01bc2438491091e124c24684ec80df0a2c2ec82a701fa23a435b840f0c6a28cc126839d0d7226340d4404397f6294c5e4804300de195c329897107f21ffc102828b07d901be0218bfb179201bc4b883f880df25c45fa854317922fec5298b7900862da40378bf50a722c943ad8bef116617643d681210ffe12340408ba3062613aa037c48d090e1244249848f098d010e5fd8a53008601bc32b8c8b12e202cc06386c080df2f245fd8493091e0474037834f0a1e1d6c1b3808481671ffc10280c10a3d01be24784910d7604745fd8b79090e25c41b38bf70836068c5f98615110e01bc059411d8fde2fca021cbfb14a62c9456589230256010c64580c70a5d010e021850f069e2c945fd8a531596248c095892515d22f24249848f010b2fcc30a88870c0a047c13e861f03d9010e5928bfb14a62b2c491812b0086322c063852e80872c94247897105722fec5bc8491090e294c565892302562f2449485f90d76106c042804317e61854233806f036d031e5f98615023902164b8892916f20a2c14b89bb058101c615a842e80d317ac22381b3061d018e248848f0a762fcc1c68b8d0c2a1aec592835300c6123c5928ae905b2031c15c80b30ba201a2031c071044602144b781af0246018a111c5eb0446093c22b406380c6103a038ca030caa19641f6857c80d301a43d880710d2d1b0632b852f035e0fb235dc3c314260e7a142c38d0a761aec07f8929050a0c7a1c6c7570e360e3235dc1af0d7e0a2c35d46bf8c560dea350c1df0d411aee35d857c8d7b25b422546bb85560fb235cc3c314260e821f6c8e707d91ade5748acd070e039c06989508d5b2b9c3ae87570a3a2daa350c26b06c50d9e4b683668997014c265450397f6013402b87010a0519ce5fd88e90ce50e664738903073102065f788b301010de6642837886ef16c45148a0a81032fbc51885d906ee020414586a08d3b0a6c34e406980d201d43d8457595be2b945b044bb978e24942ba42a7854e0abc05b84ba8d330f1c2e286988d431764518827f09911a66350869c8d0b1f9c5d284748d0301a434b45f38bae1eb229dca250be5093e03b842e846f08dc127430b920e0c2a234c849108e11944ad80fc861728c4121c62d176217da109c30b048507b62488487110e18545fb87ef16fa2f242468493091e07b41e182ed006e084c1cf8bfb14a616945b5853b037107b65fb841b0d3207b42e283b105d909262348248823335cc08c41df9ae6077a089cd73022509ae340826a860b1a04182400b8d02002c72a8e6a840f1a1410342438d0a090a355c4691ed91aa63408e528d471a04728439b88d23dba095cbc90ffe2004145812b15ed0d9e492839a80df1854443836700de1a621b3c88706ce1a8c1e346a780ee25321caca310baa252a08fc11f17f5035603b81b301fa03541ca40b3816606da0f6c1a903d90ede1e8839c86470edc19146a5806e0bb221cc84708711a8e2e286a187860bb234fc037009d1a6e51884c28737284c5e7865b07351a565e7865b10f9106e5fb83b908351a4e1f782528d2311f408284e08d1f176413f840e8d17176458f87b08b4b2dec2d2428797ee03ec0cf828705e51a2613f86348d0f15ec79c4685a0be166c83044699ec611a47b189751ec911a65fc83451ec902ee05d846883db202c1b3869900de07b2341c38103da0eba340ce47038e3922292cbf51cde39ec292467f87720e7a327c03b0bae193a1ebc56b07ad19f6198839f086a28cc16982108cf715c42b38b688a97152c80442618b8a0bb20dec1bd04c119ce5fd8a97070d0f7e3a3864082c70f7c0b1454f8cb2249c2a742019d060804742467182a608ec119466f84ae108a335c25702be08ec2b282348a87057c12b81c70ad6150c11444538ad6114a331c3d10741193e14584848c970d3c1ce41839ae62fbc6cc8509030505e66b981788c93176451889568c8f0ed41d146458fd61fb407c417982f2044c2848d9a8c87040407c437d836626d44dd837c8c832bcc6598af0852f2fe40cb829705010ede1d683b68c7f059c7468ea08c7b143c283822a8c7718ec5af45e78e422a4222bc3530bcd09ee5fc861504f5059e22b816682c7115c0b1417d88ae05f20a2c457028909ee5fc8b7d04f518ee6518b688aeb19442ba463994120e7a2d1cbf30c2a168a15ccbf706820ec415c463784aa08a2027c04f071d18d6515840e8c671594229455d963e1572318c0db017603f22f2c1c70fde1f9c2298bf4894f2df44b88b6288ff011c02185d90bc90e3652b838c86773a4419d8351094d)) (q (ReplayFast.packedGroup 6 0x2d9c65d8b60877b15a45fa424597ea09141de440991421282103c409040d03064b980c086a725cc1a9428387860a0a072c0e51f3500962b182cf0c71007e3a382e28033009400c801e8b4b294c2d245898b1203f2302cbf30e06185c44b860488772ec421d46e98dfe04d2373cba3139918063738bf688c7110c05d445f979213121fac463186e117a1b4c3f50c0105de06f836881cb3e74072817686eb2fbc14d80fd0c460dd2373c97117f2260c811898d0a0910165f98b7b08091b9644b843685832c5c16046d394ba1b4a2d3cbfb0e062dec06d45138b4e330c28946e396f62d8a36fcbf30fde2fcc38188850a611b763818b7b071106ae07b852d00aa06aa336c66d17e51b4e5e38b17124a17c205ac0b9016a04d227cca4b0da50e06512825e841f2894107412f825e13e41c046d794520752184c30917e5171e38185c686131fbc44283088a7b2dec4c1853c837b0cb40de40bb883e02ec07e46d396321902367c52d0b390cee73085251cfa0cea365c1210e4207aa037cbf3112e01ba1cec01b07391b261da83828d8f2bfc576457b945215ea1f8c1c70c6e0fc45fa460986821822362cba50c42210a2bfc257092a108a277c4af09dd0f4e1e987ef17e50f4e5f9888517f618540fc421f8886087a14fc29f07a51286582857e864b128419282f08ce70ee40dc83828cdb18340fc43ff910a1c0c3c141958c26065214eca4f0cd903ee14e80fa877f2fcc37e8783016e0efa10fcbfb07fe0e24339821e8d87109c1c445a78ff2169a360cbfb0d7f2bfc35bca5304f116a63f785a8852b25c414a46b5921209921b0c1af06c11ac631681b311fe2ec44e743c78b7e0f1a356c45100be1e02355c3ff083903a65fa8533027207aa049cbef01d2024a087cb05021d1aa643c887b15d50b865ad8b5515d50b7e17082de88d3256423446a587720e7a350c25b084518d6480869a8af718b44e4440b8eb62f242058887026e15ea0a2c611028917460d286348aef06cc3e7832c88e322b43ad8688870b289c5d788b90709081e16b8206831b11c42bb412d831a04b2217c42f0ba21a82351c32d0d2b272465589c68d13221c34a42df85be1a22235cbf5115a1f842354689863e0caa28bc9071462145a13fc5d904fd19ae5f788b314561a22235cbf50e2a211c3354413882611aa122cc8704891a8603c87b28d3f1f8421c83be8d3317444b384848cdb239c2a041958fc210e440d418183020652335c245190e108232cc7c50f8e301a06accab01a919563098625072d193e162838287db29541f641a182260682323cf5b073518e61a0863587620e7a25ac34b069a12d2118c153046118a617e8628887f2fbc2ec88b7087d18a637181088983015c02485488183194c06042a3974e0a8a16ac5cd0f61081e1a584c0828b03f40d9839681c3011c3fd80e0801f004400782d4800b0514002418d840e06320c0c20703010e6e1cd8f80824b0494354461d9c7a1a8a26bc5b109ad119e30b8466897725e425d42058fde08121ccca4f07310fb64b783ec8bf3071433545e58072193a2e7c5710c71105e3328416859b00e4166442992f610a21c6c7e307190db61a0864681d707141b6404b97de03ac02545b786820ed421a415585a205522bfca190afd05560aa869e8b6b0cb40e9457d86520bd22bdc8ad0fc221f22a1c341029d14e650b8c068667071412b833284df287c13742c1920e0b0229ac3b5034a10d21bcc623072d0c4638e83d885432fbc14d8379054109ae13583108a3f0b1414c450d84ae071421144fb8c2e129a279c56709e513ae14584ea86ef284c3288376876710e41d944f3838a19ba276c629044913ae483869a86732fd45d8862d116e1c8419c44db9eb21aaa269c81f10f90db62af836c81671d6c059410381ee125408144c7826203ea23fc8b708fd0dee1bd80f8822b320c08a44b58abe08aa173ce8305ce3a12249c92509191246355857b09f511fe38d847e85bb0b74269417d9d4a05f2247ce3b0d4512365778cc115d510a63068428890f0b4c18344319eae1aaa214c7e509e5106e1358e62882b22cc2cf43fb84d60f6a1fccb7916d5059e750816685eb0bd45fb432397ee0b1419142f585ea307417943f7a0221a4480943cb9792294c1fd43ad8dfa0efa1cacb7d09b500be01a802e86cf2e2c5c28c0686c303e41a9c62907ed0c4e52e8bc917461512187c7e30fca03e2183cbf707720bb217cc3a1049a17a2160c28b072907e65f98b8d060d010e5f98615112e010c0fc8bfa840b071c3f385b50451010e1608bf500862fcc2d1820517de124c24782570452071c2d08bfa85832fcc44b8615010a2fea102c64d0409047635886b50395010e08e83c30922010c5f98897090e164c3a3843717f50a5e5c98b68850b085425a427d84ae08a2127c5c30d9e0f1a095c8f905f1047602185a3023a04ac5fd42238e8e2bfc2ef42058416176451880f90516240420a41ed94621872095cbf316fa225c30a874712e22bfc2ef851b0b4206cc2db8616823f052c07e85cd06c1047601c85ce81ab275c28640c18fee1afa059cbcf115a21f2042cbf3171a01be381853480d31efc2e1877e80c7387c350404392e2010c0428bfb16f2134408e8bf30c2a010c2478493010a2fec5bc8405018202cc529848d09222c9408f8b6b0d5a2b9403183ef0456) (ReplayFast.packedGroup 6 0x2b9c56d8b8d0bd622143818443032a19920e9c20d03a505de0bb838880f301e43bd46c388861542352c4390d8910de02084368d0f1d6c58f848c85673cbc7a082b28d033a143898e828cd73c94186441b8fde106a0abc4cf0802055c24e466597f61d4457f87030dfe1b0a29ec85b0dfa0aba135cba3094d059e135816688372f2438343999cde0e62177c43905dd02a6054841f01f90e1e3ea86d1000f214c00342ad8fde2f3429e40178ec20ab200ac017002a0b2c2e842ef85de03f20bbc387054a05da1f0cb7b05450c36796830c8737181c0dd439988360e620c2c18507c101ae2e282f280cf01ac033877a861b0c341cd4659961e2bec577464f86820ec432743999cee059a17cc64b05f10d462b38350841f073c2934045841e2fbc022804709d5083e5fb8ba307322fd412b81c50a66196406280c31642298c4818665041e1b2c5488bfb15321702332c659004a2fe44738bfa873319645fb8bfb14c62e943908b2112062a4406280c307322a645fc85c1004919664c48680851f0a3c5fb4647859e1a9224ec4af09390e6e323839b0d0e3d02025cbef07a2012a31fc6c717f503de16480f6882f105c5f7463187de221411543fb8e062fea101ca330406318c1d0435184ba08a20b3ce5717e618fc0b383511cde0fea30ecb570175181e16782d3163e1d1c1728bfa8bab148c42b886112b2301a2e0ca25011916f6255811e899b07c437843f5899a0fd22c7cbf9171a0e4a2bbc9d50cb215da1afc35f09511496092852488d3163c0d9431988d210e2182cbf30c2a2e3403741a197de199433541138226123c30e86070341002e1828630800b002c09283190a4a001208cc5d502310e6e7ae839a86bb17041ae430d8b823d1a0bcc5bd06b9059e7478166824b0494733400b824a002a0a1c1790285044e089830c81671f8405946ed94661c622b7c5670add1b3e16886ec848b1fac12242df98ba0b7a340ca5f0d01189e162862686c315ac1b0438180b60e0232ac9830ca90b2616486ce858300ec1604325864a2fda14ec96f05391c4e02687128cd719ac5f745a597921692318c3190c611bd611d86f4800b05f400246318c620012149c2cf05251c963ad8492859b24a4166404f806a05a4168804e8bab044c0a143359792294c19a42cd8baa0b32391c84906411b7621b8bfa8dab025c36a86dc8e3f1f845e484c48e3b241c373408993ae022434a46819246150232fc0670d01141e1dc82cf07410236036808c874b0e9428383a08a6f0b3c0dd435b95f60d6a0bfc53702fd024e5f782570125001e44a80068923010401f877c80db01b44a5443197e6184c04242b3892210c2058c0b101720aca0a7c013001a06940a745118556191405644db8ac6100428843e18862136c34383e08c4f0ee41c1418d97de197c313818c85c7292c17147198c5a271224ec2cf0ac61272094c5bb025113b62768bee83fb2e9c0fe8b5e8c37186c649858e8e2f0fbc442822e8adf0f441a083a8825b06042b7812c8e27016c3174711964a133c24645a992e216a209acaff026918d614586348cc70ee416286628deb057c12944d79c3e0d8c26b4631867605f21eec631056502be05c80af0f650f6e2968636813706a404d84a880c7018c1ed435d86ba0f743438f4480bb0d4c145805c8ae725b42b944d79c4e123a1c3c38717f501f6041807c86ff2e8c4b88b6a86c3057c1028bf283c70dfc5fd405d9462078c1b0403d807a2fbc45b84d714520172249cb1f09251b7e45588bf180d167e58f859e8997012402684ca8bcf2c642f346ab97f62fcc5bd8aff0dfe221437a4611949a2fcc36f8b7b0d550516317814480db01b44aa44818c5a28a4068437981fa10e43128842850f00fc143434986921202190c61106f1051607e829b0c460512147c321051d0e2e5888af90c810e1e1c38c9107150dc6381878684030dc45f740038402000a387c28b0de519ae2ec866a86f31b344eb837885d329742d74215842a1ed2056cbf3110a19b2054c0a9015902de05880b7103502b605682e8851f0a3c179470d97de176415841b18b9a1efc0d8465592e213dc5fc4579887206cc32a80fc816722142bc80b28d9f00d436746d78c5a2ec436b470b97de176451888b70c5a0dca122cbf50e3622b421c82448e1305742f6470794a61c1a086cb8d109627a4556810c887b2c7c30d40e58e8e12a421e400386d6000c072465b97e62df430a83ae8caf2fec3818aff0dfe098c361465384b622b41164381836623ec4b6838087e7195c5f9887b10ea196c32983f317f5196e32d802517ed0fce1f9870796f61282382c2cf0cfd1bfe5fd870315fe036a37ccaff04810cae2af832a8b9714b412841298b9604a237ac6df0e06109c2b446f394ba2c5c57545c78b8e2fea378cba30b5e328c5af46ef838e08a202ec62d00b9035631289d7174e25c406a859487db248c1f643f992e2294c1fc44f98e8e13e2376c5db097d1b261a086c8855b07c415646eb8bd2037c176414580b2012402b81448dbb2fbc3288a29044909865fb82c704c1083e04b820e837b06f45fc4673858a19ca1bbc96d06ed1b3e00886ce8d3f1a7c5f944b598c612d2151c9830545117e3f7845e858300e416045698dba2fea1efcb1f07bd0c96163832488e31f8423844c180b21302189c9710625138e59284e28943)))) (q (q (q (ReplayFast.packedGroup 6 0x1ec12a804f178e15c409c807916fa00640308a6b0772198c0f182c5086a2fbc1d08971004e28cc2cc849507b61c5c080801b03d6166c255807d97f60f9c473865680f701e4027859917e901e600c812f178e15c45fc83b5086a0cfc1a1852d00f209e407b8bf680f3013c2b88bc717f2006427b8bf50b2e2dec5fd401980322fea033c2c90b1900660278bc7025e01842b88b7b00ce071c5a38b5307e205940b4816d078a1be457f870307de110c00c8a6b07da13fc27d401995fe1c0c5358bf9076a06942228019010601f41f38389012e037c05c869504e20dba033caff0e062f1c2b8808b00ce095412e8bf517de01e44c68971168a2fe41da8425131618b44c485ad04c606ec07680d30dd901e6033825517ea013c5bd859680cf022c5bd8703025e15c40308a6b00ce1bfc1f380c500f21d2403d407980c229ac5bd86ff025e15c45e3898d12e22fe4222849715fe1c0c109816502d202d2033c12f0ae2028c3a4822d07de2b54571808b15fe2dec381806114d61bfc05d806700f21212051c08b15fe2dec381812f178e15c40308a6b01462fdc1dc86ff042609440b483c5092a0eac013839e8147013c5bd859717e9022e57f806114d615a2030cbfb16f61c0c36080db018a028c57f8a53011604bc08c8bf50316071c3f986170466114c030418b97f6013c5bd80a314a61282030c263067a01842dc411997f6013c0518a5316f61f9c25040db81462fec0278a5307fa071c0978b7b03162fd43f887f308a60a7a051c0a317f6013c4b88bf7025e15c45bd808b0b3206645fa81ab0c6d028e2b88bc717f20ed408c898d074628cc5fd8b7b0e061b040628b45025e15c404583f115fe294c06d83891316098c0518bef042609545fa862d037504660278bc717f20ed4097857101162fec5bd8aff0b2e06645fa84350c6e070c19f811880f72bfc116821309ce01ec131421384a208b20ddc25b03760e9a051c25101450666097804f0ae2022c1f88bfb16f62bfc529870301b60e242cb8bf504a60fbc12880bb15c62b540338079090904b60cc8213025905ae5d3816a80132e7c004429f85162c7c2f841ab809e078c26e829e8233137412a81390c6e094c13c81ab092a0fbc24d87470f8604642ce4279838218da0b5cbc7130618ea058c0df17f61c0c5bd86be811709e40458bfb04f2071c2d0408b987a2fec57f816b02da294c17b857116fa1c0c06d838912e20f1438b82410616110c21380b1168e06cc2a9808b0d2909e60b6816b009e09e45e38bfb07a7294c38385b30d8d0e064c18bc714ba1bc213cc16502d22fe40d28bf7078230f40b6816b17f61c0c5bd8a5315fe09e41c480db05ee037c2b885ad0cfe0b2c041836f016a071c5a38b530e2e01f4213809713ca272205acbf917ee06945298aff05ee15c433f870316f609441e283ab016a2fd214fc1c7092a0a7c23a40038d02000a151cbbd05450da6514896d0d610d4657f84f886170fbc11d83be85df051c07e425187de08ec231422993021b5a0edc6db0881076623283bc82c32fec52a816083771ab421c404f97ee0da4097804f03b20c2c5fa81bb038a18cc36941d9825e0e045fa8255038a076c1b4804f146204bc1c08bf5038a09540748097037618cc0b6815303b204bc1c08bf5178e06ea0ecc1d917f5076e2b3822883b3249432c835112da1c0c57f8711091a0a8c0ed8b1b121207644e541bb84aa159c303825105de05a40dd43ad92da301c1968b9b0af50e065fd830506d32fec097838117ea071412a8369075a2f1c1b443ad875a2bfc4928a5309bd0eb62b3822887032fec01e836997f2159c2ff860686a329ac31f407380e60392177c165039a08a2151ca111132162a05ac897016a110c17741d9865a22440ec8782809f159c027421b93a6086a0dfc703171a19b40df41f7908e0eb2027c04f16fa04bc5f7825d06a207dc114820517ea143c5fb844f05462fea1a8c16502d206e45fd82d902d205945fb8a5315fe137c5e3839a837f098c57f83be809f04bc5f7825d17f2013c0df816b0aca11540fb81cf17ea0da401e8bfa80f301cc03c404f809e2fec5e387470925013e5fc8bef17ee04bc2b38341089e013c1a88165073506d62ea895b0a450466020877e8227044c0da8118848f28c4256821c82f33c940bc4181920212620bac19103260fa42a581752036060412382128237046c1f543379f2a3e9a18bcf9307c905d68268174821741340854213a09a084a00bcc9f002d0c1e4e885768027004c18b42c98a7a2fca01ec7e707c100e601c803b0079080e029838083c7003416441958ae217d20bbcb1f0c9104be0978bfa82330464247412f866a04bc200841a825f0f4c5fb820308362fdc3818b7b059e2bfc442812f03c6037c3ad849108861844183412f832a2fe45bd83410e0622145fb83b9099e1fbc3a8833715fe04bc221841f09c2294c0bb43bf8886107c1df80fc8407055c20d4195832a158c20d419597ea15b42898195174e16a20cac19502ae2fda0cac703110a144c5c68bf517ee0ee4167875115fe0ffc221819504062fd4442870307021a7a101c647040625d42f584a88a272fe41da856d17ea199428982cf17ed144e1cf85ff068a144a332cbf50fc20f822b6c56d17ed065602c81948adb2f3c2b68bf50c8e141c519841b004a055c1a78ac917f2) (ReplayFast.packedGroup 6 0xcec0be81791cc22f1c33783ab0102071c0e0825716f63fbc70f8fad163e33248008bf91eea0ec42e88127049a09241cf815d0d9e00dc1c78f8907aa263411b822d01ae03342cb8b63047a366c6d68e6f056e077c0b380630cd607540c88003178e3eb45e08bbb1e722b94242894b11f626dc1738f9d02c6116c15981931efa152c0454003a0463c9400140b796f62c7c2b88bf5174e1f9c2cc838d0b2e09c45fc898d1312262c0f883b10b5a065409185d7081e252c64988fb137a10bc1d940a9800a07d42b8806b02a608145e38cc917822eec5fd80a917f21682054cb7b02a6081412e889708462fdc0aa8b1f076200542bf8bf502362e9c1c6830b0b2e07c44c6835f0eba24a42eb85e50b5a252c57882fd137a2be40ec408ba0363e3c045406b97de00145f9806b0b46026a035cbef000a2fe45fd804797e6026c3f880470bb22c7c3a38bf7076202c444b820b14621c0c5bd8aff00d20f6405488fb09862534169895d05ea01aa04dc20b05160dba034c897066d00160028bfa80c32fe430a814900d206da001cf2d061a07540308175030a116c001816280f3214c0a8400583ea15c45fb8bc7058a001428f83b702d20f0c4c68bf916f21774260818f03ea15c45e38bf7058a00140b48bf907262fd433781c70b4100165f98bef00f21d1c57f800516f2026c644864d17ee07d45e382c519922f045dd8571016e1c0c44b86e50762093405885ab0b061e0c0b085c505e628cc3de87c1022613ec194810903c901e65f98005018e2fbc04d864d03ea2f045dd80f280ab2fdc12a8055112e108c0e38079092903ce4b88b790bba2bfc3a3889701e6239c13d81970cea044c1b840f38c2a1812063c0050726026c5fb81f5178e0b145fa85710762053c2e7833f06b2157c129818703120bb205bcaff12e22de42ee8615112e1c0c3a386e50f06110c33a827b0a92239c30b80b680f3031c0cc40059d320e4c6c281431b322fbc28480f30a4a05f400281f517ea2fe47ba807903ea15c45fb8bc717f22fcc058839880f3382c0c1833d06ba092403c8bf28137026c07b81f50ae22f1c5fb82c5013605a45fc839317ea19bc0e385a0831f1d1c25481350e062fca07bc1f50ae22f1c5fb82c502d22fe41d18bf281372fbc07b836b03ea332404d8bf28117063c045409b8e8e2bfc5bc8317112e1c0c2b485a70496058421387830c2e0c8442a809a83f3054c31b40f797e60e9c1c98bef03ea33241b5897116f217743a38aff17ee0b145fa85710c2a225c381856903f2093c1188b1f1462176405780f6846308c4157818703120f744eb8362874f0dac5f781f519922fcc125caff16f2082c44b87030b4e093c0b08583080e092c07e85bf08cd0e8e57f8b790c2a0c5c44b870302c2185c408436b83ea2fe47ba8e99072636140a18d9917de1424079852502fa00145fa83a31c16060c19e835d04922fcc03cc74715fe3e245e38bf707620b147d68cc917822eec2b890010162225c38186e50446146c3c18f250b8a164c1b587bd0f820c3417983e308b60c9c1fb807901620b141d882f3064e0fdc3818b7b15fe40041478489083a3fbc2d3859b084e1a440ba820d07ea180435a4079a04601e47f743a397e607d45fc8bf70ae22f1c058839987620b1417a830304990e4e1c9859917e50e4e0fa857117ee2fe45e382c502d210fa131c7e70dc501ae57f88970e0602c4131806b0ef90dbe34d890104a10d8e3758392862f225c18b4251841609420facbfb17e6294c38387f303e90a3e16283b1051e1c0c57f8489083a1bfc2138691020a131c230435f931a260c28241778aba240434d8177058a15f21a4c0df0a9907d658f870715fe1fc414581f4862316fc12541138f7a1f041af40f38226013a070cb1f0e8e038414582e481371f044b8870316fa1854188815108ea2eec5e0809b01e614e21a1c2c709dd0cf61cc8362866f1efc2e1837081173fd404543178ea616420fcc1c703f10c46529897107f904a609480f88617183c290429f97462dec0f181f108e9046e5fa81c70809022e802811b01150a5e5e387068143028438d858882d715ac126413d827a05aa0f5c8970e0620420f1c7570621016602c87e703c503665fc832d03d5032e06c80cb04c9059e0b3836284f3012402c80f684e32fd431288490779094623d80f88467145429484da822b2fd43f38ba5022a1062109cbb10e4222b41bc41eb86ce0e420f1c721116e1a920eacf89062d070e51983d1011906065188989030106ee400898b16bd01e62b88bc700f106ae4c18ba70af501560a982c500aa12fa0ccc0010575005e3b180168317093c07e417f92e216ba0b6c2db02d30f4412641658c460892030c31702ea01841a4845a825f1acc0ea82ba825b2dbc14b41198c36112a085cb1f0e8e186a07bcbef01fa188c2c281fe81db176417f81ec81b7159c31c40d3889a03f2062cb1f14a624945e380b995fe07d205acaff0e8e2bca051c68f17dd022e0859017025901ee167854280f33eb40ba40619f120c5c7c7833702e9013e0a184d68033013c5fd8a5316f6018400c867109410186097806104aa00642b8848280c3013c5fa80610fce1c1c5fd406197ea04bc00c857109e210fa013cba703e218ea00dc3cf0ac205fa00ccbfb15fe013c00c806114d61c1c3f987f10516178a00ccbf7025e)) (q (ReplayFast.packedGroup 6 0xe440d484c100c212a45808afb00ca2f045ab832d008e2fe430a8b7d03520e440db803700f101965be800314ba0dfc57580c30c2e019418840478b86197c03b80a8806f225c37e87730b9203f2003cbf714260eec2b3851e80032fe44b8800316321d1c01b802500022fe408a889716fa29740378a171432011c3dd874716fa000c52e85710cf60d6c096823f04d21b7c003404782fe09ac0e38047158a07e40a4406f97f2000444b803700061d1c1058b7d0086077452e861503d209ec1c885bf01f2030c17d83cd13aa274419686df070d011e00181dd04a215044c98266806f2fe44b88bf90002000c5be8a5d006e15c40bf403797f200045be8747112e000c0ee80470d0a2fd452e8b1900de0aec33a8267132605fc5d1826b0366150408d81c70f7e2b1401b877e80df225c5fc8b7d000629740a18ba30366032c133829b078e13ea023c00303ba225c3a38bf916fa297430a81e90b8616fc28e8043035209ec1c8804701fa0aec4f389ed01860bec1e68113180e1b7c206404783521a72021ca5d17822e745b4400180020ce400140018ace000201dcbf9171a1774055402585fe31dc0a54001804a19445fc8533038a000c58c8bf712e22df45d1874703ba026c15d82c50002241413280cb0236275c254811d0f62178412a85cb057e1b2c1ce8a33039500de02a842304aa1ec2012cbf90286225c29981c50c2a000c4b88b7d1746032c0128037027209540f982c9028900de5fc874700062c6407640258e4600da001c03b0006158c001803b080205445fa80430a662fcc1a08bf70762156c5fd82a514a600941a183fb00de1d1c44b83010dca1714130828f064e0baa012c043004a2fbc5fd804681571d1c5fc8bef112e1c0c0b186e500c604d431186cd0642286450b8675017a1f0407181670449010e5f9802517de010c5fc8971025e2fea037c0df15fe294c2e3404397e62fe45be861517ee00ec001815712e2158c200815117ea00945f781c5018202dc59280430bb2037c0ad81971432082c00480f3015619e402a82a700de1a2a055cbef01e6274c2ec805501560a82037c1b30f960c1a01dc03b17f5015612d88b3084500ee0b58b1f004a2fbc51885d917e6000c0a88bf508be082c5bd81c50ace015403780f301b22fe430a897107da177407480d917f20fb45f9802517de082c02a80f314a6119c01d832f02a503a607e812904b609540ff84cb057a0ad43f886fb129a26e44088679050103660128bef17e6082c02a80f30bb228c40b5845f02a22fd400181c50ace01bc58f80d903fe025c07482b9081d04a65f78bf508be071421140e997ea071412a80e881e71d5c31a812281b300945f7800317e6117c2b3815117ea05ac0e2825b084501be02b827880ab000c0128bef17e6117c2b3815117ea07145bd8009041605ac58f816117f218544b883ed0976177409180f30252193402a82bb08ce185c21186fb029a03f43e787cb00de204444e867901b104a60128bef17e6082c0b08bf907da048c5bd800312e217740a88bf5038a28c42ec8533025200945f78bf3041605845fc83ed0246294c233803b065e054a094c37505420a6c12d8225057e0f64145812882c3294c0128bef17e6082c0b58bf7076205845e3892502ee0d242ae416b963e2fcc0128bef0006294c06280b516aa04bc0b0804682cf28d4603416395fe1d1c2e94143912e093a079c02517de2fcc0b08bf912e218545bd80090982050c50c864d01e5050e0018bf912e22fdc162802517de188c36689d7044a17a451983a4825f2dec2ee8bf900122bfc3a388970e0604bc03487830bbe050c03187bd0f820a6c31180e30a710586001856717ee0b142a1415595fe050a0a9cbf9171a18540018b5703d50546012843e81972fe44e980ca829f2f1c01c85468197032c0cb414389521ba407e4137887203f438a8842806f225c01b818a825f2eec20440598092016200dc05300b60da2009c4d904b2006a006c00d002504963f0821282371abc0974111837e2fca060c5650181042645686a081ef159c32740cd83ee2fca035cbc30199002651a8008802b2c04151401180220052012cbfb000601ac5fb80f7004a031207bcbfb01ee01ac0018bf714a62c7c062863905a6007a07bc5670005035e5b68b9516d5033658e8384818f25b432540c188020d0a037c9d1143e285c314406b97e62fe45be806b0c2a01bc5fd40b782be127203ac1c504ae2fcc5be87e712e218545d380b7084608bc1f787470aaa17bc40f884b104a211424f869513a206cc22085c30efe01d413a8a190d2d02de5d38bf316fa1f9c30a80c1110e2f242a28547075e04dc3b184d280d72fcc001856700d502a6370811080d72fd4001806b038a19bc5fc8bfb011718541f683170c090206297837a80d72fcc5fc861506122fea031cbf915fe2e34030400380062fca027c28b0bc5000e001841b17f5000e0018bf2806f1f9c423846c80170c5c1f684fa800b0a340b981a68007000c5fd8703112e01ac0fa8bf719922f1c58f8223062e2bfc0028b53168e1fcc3f8861705160c54480801f17f2070c167816a800b2fec00181f515fe33242d388970e8e146c3818b7b01760e22001c0a900d600140fa857117ee2fec05b866f038e16846c280a9009e050c0928e99000a07d42b8806b17ee2fec05b8e570016) (ReplayFast.packedGroup 6 0x248c30b807917f61d1c19a8aff16f6094c2dc868d09cd01e6572870717f5012658f874700920b945fd4049963e01e402984330d32012203cc06901c201e4034869b11f603f45fa898d0032002458f85d90e8e128c311808f17f503865f780e117ea081405a8bfa81c32fec05dc0fd14a62dec37f40b588361c0c3498530811f2c7c3a38a5308362bfc5bd87030172094c1208bbb07de1f0420f820d168e1a5203cc07917f501265fb8049059e02c425882f080f303143828bf680e701e41018b4f167203f4047857880930124039407592e22c7c3a38a53016a2bfc3818b4903da10f403a844281530ae41728bfa81172e9c5298b7b00860382034cbfb01162c7c3a382e515fe24a4491861700d21c0c5bd8aff14a61bfc2b488970175011e054804681172fdc076808a81a709c4069408b97f2022c5fd40f38c2e15d2076c17102e6069c0628bfa80c72e9c3f3862d00c5023e424808f022d01965f785d900ca27dc23740a18a0e2c7c5198118812f2fbc2ec88b70fce212438680870c4210b41cb8ba1012d01865f7816f00c206043a084d480c3260c5d38bef0e1605bc0c088b70356018424080a109a903a65b181c901c7263422240db876a15bc20b85b681b3187c37b86430205033604f80871035032e0f8808c8193260c2e040c79132043a060c4a9023e09cc12d82be817b12e417740b380fe02ca055c4270886041434880aa816f2f1c1e940b388fa02ae23083f5026203ea054c8970cee079a04dc1c504ae0afc10d4097972e12e2028c051001d02564b68bcf115a1f8420186670cd21d0c23981d7016604942ac85b10255020e1448bef007e08ec1e0855f010604fc36a80c8810b2c7c3058c93085d01ee57f83df031a0aaa03cca250d7901ae3df82d4804b1d1c45b8b190e422ec40eb8229004a06c418e830f068e12041bc4015916e01ac00a8747163e1764345861b040601842518411095215e436c83ac80ef095c0e28bf9171a25b403580150e8e13f438b86f908621f043de84a911d206f45cd810c803f29ac00f8bfa80eb096c38b401b976225b445b8a29003616f2037c10b163e2fe400a806b0e8e080c512896d00de096c38b8075089603f44158b7d06a901d64538747019a0524414882b15f61a8a037cbf9040628944b68557089603f45cd861316fa06dc0998a0d105a0852036c60d06c500be18f820f005d019e30b81e080cb2fbc515827e803b194c00e406380b6015c02688b7026d018645b84b6804b1d1c58c8024808b149c3184037914e086200ec1d10455001e19c8bef17ea2124312827102821bba001cba704c50006000856b000200740018037000e2fcc022838102d901165f78bf317f6000c0f1806f0c46019200ecbf3006e2fec5bd80070002000c5fb8381059e0ec400e8597131a0e7a00ecbfb003a2fd2021c7f313162d8a00ec03717e6106c0018381000e00045fb81e3003a2fbc0028061040a0c5c14f4037806e03145fd4037800e000403d8bf6800f01140038bf317f22df44b8806700c62fdc00082cf112e000c4838ba305d2010c58b8ae715922b945dd80370292070c35c40678ad60002031c003174600041b08076800f01b43a38bf3112e2fe40228067000e2fdc00082c70aca0f44063806317f501b60338bf701820002033c06712e22fe2033c06d000215940228bf900ea00040228565038a2fe45f980031632019c1a6834b0a4e0c4c224406d97ea2fe41828bfa80cf2fdc00082cf17e6225c5fc80450006241c30a86bb0a762df45d1806d0bee06dc04b8066808b2fec5fc8bf3008a25c401d40458002011403c8bef17e62b24572800317ee000416384af17f22e34281800317f20a745c68615041625c40f180f90a5617142dd81b306c501e65fc800317ee000402280c1052901160018bef0002145c5728bef17f22fcc0018ba316fa25c452e837f0c760b040224077800625c452e8b62808b000400180450c2d01be381800315fe1d1c034855080cb000c51882cd0439005e31181d280032fcc5fd8001002e0ab40014017800201945e480030fde005c52e8ba303760774387406d8cbe1a9a032c00317ee159c00080650a860b4c3ad8bc90de50196000800306262fe2008c0110afd000600186d300ca00040018b1917f6292c00f82d317f62bfc3a380690e06000c2b88bf707622e8c2a8839f07420d14519847680cb000c52e800300022fdc3a38b1915d60d5c0ee80db12521332030c4f300062fdc008866f0afe071c07f829f17f5011e5f786cd02c90076001820b09d5002e496861880030004001835117f500065fc800117de000c005801d00c9002e2cc8a5d16fa25c45d18bf504d619ec12b81c70846002c5fd403797f225c45be88970e8e18541c884c1035201844e889d50226110402380fd006e214c157406597f2225c30a808517f500765fc897100022fbc5fa84f30ace11245fa8257038a159c5fb88970e8e000c58c8bf903ba01941dd8a19000e241c0378bc116ae0074080834d012a0a2c2d6867d035a01b40da865a803b000c4838a190776285c5d18bf700ee274c4ea801d112e1d1c32d862f10ae170c142401d835a025c1b28a3305060e9428082cb003a14fa03bc00317ee1b9c34a8a330506025c1d28277003a0b2a037cb7d14ba0dfc3f9870e80cb2fe45be88970e8e000c58c861504f6))) (q (q (ReplayFast.packedGroup 6 0x24bc00540178cc6005c5f74029804e2fe45fb82c5077207145d1865514ba006458c87470056009c5fc831317ee0b141dc8ba30caa00643a3802917de00d452e8b19178e02e45fd40358cfe0e941a6834b1466149c2598227036100ae57583cd02760bec5e0867f0cc60e942808bef146612cc25580530362030445585b4805301441468672804f2e8c52e81dd0b6e2f1c013892f125a019c27a4027978e297458c80b917f5003600c800f000a195452e838117461d1c5fb83b9058a198c1d08bef1466009c007800507022fdc3318bef03ba005c006402797f22df425384ab0966010c0e381b104b61c5c03e40179252248c123400d97ee0b141dc83810cfe0cfc006865514ba1bc433183a114662fbc5fa8bc917822eec52e8b190e8e2fec1718aff0e06149c2b4825315260fbc37c86c30f7a005a007c00517ee0ee400782d317ea00645fd8a5316f61bfc1f380c3004e0714009802917ea07145bd8a530e062bfc002865505a61d1c5e3892f13ea281c4fc838b0c82031c30b8b1d01ae00ac364825717f21c5c1df402b97de02f427686030f3a1e8410040298b6e0a645fc807517dd009e00782d3000a2fdc1dc8bfb16f6294c37f8747004e02dc14c83a114661c0c57f804702c5009e5bd80050caa01e4007401f9452007a007c00f0e8e2fec58f82e480432fec38186c0802700845fb83b90802071416d80130682036c05882330752024411c832507921464148832280432fe45be8bf7080214cc0e282db0e8e2fec0138aff0e06294c19386c10ad2169c06f80ab040e18c40b881730a4e06e4059401f8ca215ca007cbf5000a007c00780c517f5003e62182db0e8e2fdc1dc85070e0a0c6c181800f092a008c17882eb0916010405a86dc803f0014014800505b61d1c1da801f086a17f4006833f0606149c318802080532fe401480c517f500a616d8b7d17ee141c181802797ee0ee43a38bfb15fe1c0c36080df05e20bac2458631092100860588bfb086e0bca00fc0c517f5001600f8019163e1d1c48380050042071c0e281cd039e2fd430d81d7176209c401482b917f206cc013402981fa00a45198a2506da2fe45fb82cb006100a65d88907163e252c10880dd0bae039c315826d0bcd009e494828b035e18ac4e34021803e00140138bf9120e006458f874714ba2e8c4b880210c361c841ca80d50896179c01b8bbb178209bc07e402197f225c400c81dd163e1d1c5fa802105a62494494892305520b6412383a50a022fbc519825706ca1c7415f846880432e8c4838b1f0e8e00840648a3317ee0ee414982e517f5009e002801f163e0ed41a082b90b5a0086483894b0bae07745d180ca800b007c0028bf70b322fe458f8ba314ba241c3f383810042022c5fd400597ee007c52e8005038e09ac5fc8bf517460eac0748b7b17f5001600f8ba314ba07744838b1f0e8e009c00f800517ed009e5fc8b7d12e2010c145808d17ee02ec1728bfa800b2fd45d18a5d0702241c58f802703ba0e0458f87470fde1fcc275828b17de09f400282e517f5009e010802712520a7c5fd40278e8e2c7c1728bfa80431c1405d835f0c122b94046401f804e00ac00f81cd039e0b2c5fb401f8032009c00f802100522c7c01582d300d218c45fc87470c361f9c5d382e1042e112c57d8b01143e28bc232865a80572fdc013801f004200ac0e380190e8e2c7c30d81c517f200c407e8133167209c2018c203077219fc1d0834f006100ae0108bf90032007c013806f17ee00643a38b1f0c3606cc1dc867f07420d3c51985eb088e097c4e4843901fa24043098b7d0056045a018ca330bd500a6013802117f2006400f80290e8e2c7c30d8072805b037c243402b905a20ac2f9830e80532fe400c8747174e25c40508bf68043009c010804f059e2fda010c0270bfe03145fd401f97ee181c0138bf5006a013c5fc8533038a01a400f84490c6200a4492892912460aa416c83a1069e28cc0108bfa805300d458f874705ca2fea010c5110091007e0138035009e01a400f82d9069e00ec5fd401f80322fd40278bf90e8e2fbc113843d0366167c0908a310bb214cc5be8b1f003e1a6c2078971121204140438065013e116422e8bf70c0e00a45fa81c500320be433f802b09c613a4272809d033a066c04c822103de00b401880210411013e58f8747015101263228bf50e060444056809b082500d60138bf5038a01a431880490e8e00d4224804f15be1aaa027cb1f17ea009c03481c50c62012401a844907962fea01ac401038a2fe44b88b7d0c6200643a38bef044e176421e868b036607b45a78b4d16922fdc167808f1252248c16c8acb0696033437b80d90ece013c01a847900d903365f78a31019a03f42d3408f963e02e45fd404988022c7c3a383410572156c5fd82a514a62bfc38180b90dfe15a4221861c804f0124013808b17f5009e01382cf17ed009e024859917f22e9c3f380190e8e2c7c30d812701c2038c069804900322c7c3a3861b00d203b400c8b1f08fe023c4948ae515be009a047c0190e8e176445b8b1f0b322fe4093861b081e01840478bfa81db2fbc0478bfa81c724a44918ae515be07f2070c98301c5018631685d9116e049c5d38061056211144c68694817728cc5128506816b0fbc442822c811f081405a80ba80f324a449180f280932fd403480491252) (ReplayFast.packedGroup 6 0x4600383b90c4e10d45f78429029d003e5fa8003000e2fe42db803d17f5002e5e38bf916fa2fbc0058bc70fe21fcc1bb400b87f2007c50389f506fa0e42004c5b70476094c28681c501062fda001c00308362fea001c0070caa002c003800917de001416e8003020e024c025857f05ae2fdc1dc828680172fd43f384d116f62fea004c45f00120b4c002800300c62fd411d825302b21c240038bf70772003c29a83a117f22df4181800c8013000c0318bf500162fe45be8019000a000c5fd870114a60022006c2f517f6037c25e87010d6d002e002823b04a6056438481a50021000e001841b17f5000e006800317de001c5fb8663125e2f1c49686170e0e2fea001c00317ee00640038005001a0ee400786630e1217b40ac853517f218545be875f05a60e8451984350caa2fec005800d0fe21fcc145400b88ea002c3848bf7007e0ee402a849500460c0c179400b8d160c0c005801305e9000e5fa80028027037c2c7400f925e2f1c49686170e0e2fea006c00d001e005c009898d0b4a2fea00bc0050bda1d7c37a8b1f042e12f2006cbf50007001c5fb83b9001a26345fd8a53000500363f3800d17f5004e3f7875b000e2fdc1dc8689086900460038bf7077210d45e380050bda1d7c37a8bfb14a62bb457f400f800e2fdc00788b317de189c4c685a517f5003e00286f50bda1d7c5fd8aff163e085a006c2970869001e007801308d60064007801317ea001c006834117f20d3c00882d305522494491892907422fdc519803102162fd43f08447048a0202008c011000e003c006801300322fd458f88ad0eb6182c1a08bf9069e005c5c68bfa802f2fe430a81b3032e2fec3f0868711d221b422b401197ee0014003800f001a004c00c8bf5163e22b43ad860b06822fe40d987e1069e00fc16780bb006212bc30a844704be091400889010bae0202009c005000e00341a5834d0abe0d045fc8019001e1d6c58f823b01d600845f789231252176420a864500ba029430a8b7d098a21b4408400d8032003c3ad8007163e001411d800d0b0211ac5f783330bf205640ae8013002d00360068bf680272f3c3928bfa801b006458f82d9001e1d6c002823b000e004c0068bf9003600845fa88ad0c160ee438285ad003900863ad8b1f038a0ccc11a8bef04b6176420a8a310d360d4c26480a3010e240404f887510d617ec0528b7d103500765d382e10895006e002815d02b2004c003839b17ed00365fb8019001e0b641da85ad0036001411d8007001a0ccc5fa81a3081500363ad8b1f17de003420a869b07e61984354865d014e07ea00dc007000a05640ae801787362fda009c00f00321d6c16c8b1f0342001c002823b00262f3c3ad8b1f02be12345fd4013866611c45fa4011963e1ec45fc860b090a06cc2bc80fd01e203bc1b180bf01122ebc1b3400f8e8e006458f8007000a08ec00a82d9002612940088bf50fce005c21082e1001e182c21580fd11f603240e1833117ed005e003801117ea0014084823b002a004c00b8bc709262fea00bc44f17ed004e003800507ae07340af82df00222fd411d80190ca6005416c87e7163e00745d3860b0a7610ac07e840f11f6176c5fb80c9006614da007c007000a08ec00a8747002600640088bef17ea22dc0038b1f05b20b84252800e802b143c25a4013803200445f78007000a08ec0af863d05b228c43a38bef0bb22c7c4a5894f019e2fd445b87e70d1601c420780f10872021c1588097085a18841cb8bbb16ee2d3434180f515ed00460038005038a142c38481b905b200642868bef00aa1d1c37a8b1f05c21294007cbef0bb228c4207862305621a52003c00708362fea003cbf717f6001c2cc8bf9174e0ee43f38019163e00141c68a5316f60a5c3838003008603a45dd8bc1131a26240f8812305160b442d685e50bae021418c894b137a0ef4008843e801b2fbc45980a2801706cc4dd805e800f001458f8bf517f6106c37a85ed0ebe2fdc01f800680132fec2f6875f163e1764057838915fd001e5fd8a5315fe0b942e3817b00590016002805b00ae01343a3815517f5001600580091762001400c874717ee0ee4162800d17f216640078005001600245fb800d17f200643a38b19003602545f78006801f198c21a83a117de0d3c51988b7048612ac2c3400797f21664313834b069a2ec43a38bfb14960d4457f8703171a01dc293802f000e18c410f400d858a0ee400c8747001a00941c080f717dd003627b866307422fbc51988b700b2161c21d4009801e00345fc800b0b3200145fb83b9058a198c33f83a1069e28cc5f7862d116e2e9c0048595095603440d989d113aa1734228837303b60392007c00b001a2fe42cc8019001e2fdc1dc8005058a2fbc1c1850f00dd003e0068bf90016006400a400d8016001400c874717ee0b140098bf700160ed400282c5001e15bc5f788b70072003403d8bfa802716dc126816909ee28cc5f78597174e22dc316800916ee2dc406880130b9a01ac1b98b11028d004e5f7806101f9003e00582c30a9e04f2006c00500162fdc00682db0e8e1f9c5d3801304e2003c2db803d17f5003e5fc8b7d17f6008457f8703007a294c06f88e90ad219fc1038427069a143c022400d8fce19542688b7b17f5002e5fa800d001e2e8c002865514ba07745fb802717f22df40148017178e)) (q (ReplayFast.packedGroup 3 0x1d1c2b5857117f6294c57f82f68007001c5fb800900062fd4002800317ea1c7c004400597de11c43314003800a08ec001800b06960d340758bef08be0022005c007001610d41dc8bf680170024005875b0fde1a22005c003000e001400488b317de0b744568bf504760ccc0ac867317ed00260018005047600540058009001a2fd40088bf68013000c003800517f20024007400b80260014003800300122fe411d81c5045e096c2868655002a2fdc162867f0c2a002c5fd401397ea003c0018005047600540088bf6801b00140038003001207145be81070caa08ec00a8bf707720b14006819f00fe0cac35d815b040d) (ReplayFast.packedGroup 0 0x5f980010006)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x80800008090000000a0002000000000000090084000000810000004000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x80800008090000000a0002000000000000090084000000810000004000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x80800008090000000a0002000000000000090084000000810000004000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 52, 59, 86, 91, 100, 103, 157, 173, 175, 204, 207, 215, 235, 243] 0x80800008090000000a0002000000000000090084000000810000004000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j12.mp hpred)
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
  · change Q7.OrbitH7.ext p d 50 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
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
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
