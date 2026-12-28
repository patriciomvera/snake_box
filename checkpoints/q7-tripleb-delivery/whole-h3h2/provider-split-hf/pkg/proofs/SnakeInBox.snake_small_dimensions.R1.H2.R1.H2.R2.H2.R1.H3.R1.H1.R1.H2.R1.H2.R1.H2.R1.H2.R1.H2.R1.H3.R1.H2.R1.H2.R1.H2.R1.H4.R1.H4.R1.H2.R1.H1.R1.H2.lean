import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1be35c6789f)) (.fork (leaf 0x1021f43a83d) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1ba354668c5)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x17e27c4781f) (leaf 0x14c691520))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xe45c1380)) (leaf 0x1ba3346584d)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1f23a473869)) (.fork (leaf 0x13a2644a893) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xca58d240)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xde13c1780f)) (.fork (leaf 0x3543a8570ac1562884502a) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0xffdf83ee)) (leaf 0x1b235469895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1de3a473867)) (.fork (leaf 0x19a2b44888d) (leaf 0x126645274))) (.fork (.fork (leaf 0xb613425843) (leaf 0xba56d236)) (leaf 0x1f62f45d89b))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x2023fc70881)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0xf25dd256)) (leaf 0x1de33c6588f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1f63d4798d3)) (.fork (leaf 0x17627c4d893) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0xd95ab248)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1a233c2884f)) (.fork (leaf 0x15e29c4782f) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x1338b6)) (leaf 0x1be35c63857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 14 7 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 7 4 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 85 [86, 87, 81, 69, 117, 21] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(prev h 22 6 (by decide))⟩,(up h 106 [105, 108, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 2 7 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(inc h 18 7 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(inc h 11 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 107 [111, 99, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1e639c718a3)) (.fork (leaf 0x19226444809) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x102145) (leaf 0xb255d2b8)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1c22844f891) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xe619431843) (leaf 0xeadce252)) (leaf 0x1da3344684d)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1da3345686d)) (.fork (leaf 0x13225c4a889) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xd1d9c336)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x7e0dc17827)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x153876))) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x105e04262)) (leaf 0x3d06e0d81aa34862054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x14224447889) (leaf 0x13d84a))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xc357f23c)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x610a212422843084)) (.fork (leaf 0x1722a453889) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0xfadee25c)) (leaf 0x1a233c66851)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1e638c59873)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x145e84506))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xdf5b736c)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x17a2d44e895)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0xfe1dc39857) (leaf 0x11161b434)) (leaf 0x1f23646a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(prev h 0 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 16 6 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 9 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(inc h 24 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(inc h 5 4 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 21 3 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 13 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 59 [57, 63, 43] (by decide)),(prev h 27 6 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1e639c728e3)) (.fork (leaf 0x18622c41803) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ea3cc6a8d3)) (leaf 0x1722d452895))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1f23dc798e7)) (.fork (leaf 0x14227c4e899) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xe75c738c)) (leaf 0x1da374688cd)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1aa2d44c895) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xce595242)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1622b45282d) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x102dfe3fa)) (leaf 0x1ea3746a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ce38c63867)) (.fork (leaf 0x19e27c4888f) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xbf57723a)) (leaf 0x1f62fc5d89b))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x5602c)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x12d82a)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x13a2544681d) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xdc5b1360)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x2023f44087d)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x2b7))) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x10e615428)) (leaf 0x1f23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 15 6 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 8 5 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(prev h 23 5 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 4 3 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 20 0 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 12 5 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(prev h 26 7 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x101147) (leaf 0xb6565234)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x2023f4768dd)) (.fork (leaf 0x15629451883) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0xee5d53a8)) (leaf 0x1a233c658c7)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1b22844c889) (leaf 0x13de74282))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xd5da4246)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x20230440841)) (.fork (leaf 0x1622bc5382f) (leaf 0x15587a))) (.fork (.fork (leaf 0x1e61dc3a873) (leaf 0x10960b264)) (leaf 0x1b235c63857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1d239c728c9)) (.fork (leaf 0x1a22c448889) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xc6d8623e)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x18620c21803)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x12f82e)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1be2fc5089f) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x10615d) (leaf 0xe25bd24e)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x1ea3945a8a5)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0x1ee1dc2b837) (leaf 0x114621440)) (leaf 0x1ba3546689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(inc h 1 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(prev h 17 6 (by decide))⟩,(up h 103 [104, 101, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 10 6 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 121] (by decide)),(inc h 25 4 (by decide))⟩,(up h 107 [108, 99, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(inc h 6 4 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(bitC h 45 0 2 (by decide)),(inc h 14 3 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 95] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(up h 59 [43, 27, 123] (by decide)),(prev h 28 5 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x2023846f8d9)) (.fork (leaf 0x1021fc2f83f) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1de39c678c7)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x14d693524))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xe65c5250)) (leaf 0x1ba344668c5)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1aa2744a893) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x121812)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x13e25c0f817)) (.fork (leaf 0x1622b45582d) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x101dfc260)) (leaf 0x1aa34c62895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1d239c638a7)) (.fork (leaf 0x19a2b44680d) (leaf 0x128649276))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xbd5732e4)) (leaf 0x1f62fc5d8b3))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x5)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14b866))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0xf45e1258)) (leaf 0x1be33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1ba2744d895) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xdb5af24a)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0xea1cc32863)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x10d613266)) (leaf 0x1ee35c4b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 15 4 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(inc h 23 3 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 3 6 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 19 4 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 12 3 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(inc h 26 5 (by decide))⟩,(up h 107 [123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1d239452865)) (.fork (leaf 0x15623445883) (leaf 0x1398c2))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xb4561234)) (leaf 0x1822e45a839))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x110a1f)) (.fork (leaf 0x1822844e891) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xecdd2254)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1422644a889) (leaf 0x13be70280))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x123896)) (leaf 0x1a631c61883))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x1622bc1882f)) (.fork (leaf 0x1de2c4578ab) (leaf 0x154878))) (.fork (.fork (leaf 0x10116f) (leaf 0x107607262)) (leaf 0x1b235c69857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x16224446889) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xc4d82302)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1d22a452889) (leaf 0x168eca592))) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0xfbdf03de)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1be2844f897) (leaf 0x1448d8))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xe05b9370)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x14227c4e89b)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0xee1cc2b837) (leaf 0x11361f26a)) (leaf 0x1c23746a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 1 2 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 17 3 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(bitC h 54 0 0 (by decide)),(inc h 24 7 (by decide))⟩,(up h 107 [108, 105, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 5 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(prev h 21 5 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 13 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 59 [57, 43, 27] (by decide)),(inc h 28 3 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108a0f) (leaf 0x1e6394718c3)) (.fork (leaf 0x13224444809) (leaf 0x138840))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1ee3cc738e3)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x14227c4e821) (leaf 0x1478de))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x1298a2)) (leaf 0x1a23344684d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1da394668ad)) (.fork (leaf 0x13e2644b893) (leaf 0x1408d0))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0x122894)) (leaf 0x17e2bc4f83f))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1422741081d)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x152874))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x103e003fe)) (leaf 0x3d06e0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1de39c53867)) (.fork (leaf 0x19e2bc4788b) (leaf 0x12c651278))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xc157b2f4)) (leaf 0x1f62ec5983b))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x5d03a)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xf8dea25a)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1f63cc71873)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x144e82502))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xdd5b3364)) (leaf 0x1ce33c63847))) (.fork (.fork (.fork (leaf 0x10213d) (leaf 0x1da3345688d)) (.fork (leaf 0x1e22c4578ad) (leaf 0x2bf))) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x110619268)) (leaf 0x1c23646a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 3 (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(prev h 23 7 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(prev h 4 7 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 20 6 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 12 7 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩,⟨⟨⟨(bitC h 29 0 0 (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(inc h 27 4 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x19a2744688b) (leaf 0x124e42274))) (.fork (.fork (leaf 0xb212422809) (leaf 0xb8569236)) (leaf 0x17a2ec5983b))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xea1b432825) (leaf 0xf05d9256)) (leaf 0x1a233c4784f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x2023c4748b1)) (.fork (leaf 0x17627c4e89b) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x124898)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0xba16c2684b)) (.fork (leaf 0x15e2ac5382f) (leaf 0x185703604))) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x10a60d264)) (leaf 0x1ae34c63897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1a625449883) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xc8589310)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x19222424809)) (.fork (leaf 0x1762b4558a3) (leaf 0x14f86e))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0xfedf63ea)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x13e26c4781f) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xe35bf37c)) (leaf 0x1ba334658c5))) (.fork (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x17e2ec578ab)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0x1021e42c839) (leaf 0x115623444)) (leaf 0x1ba3344e85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 2 3 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 18] (by decide)),(inc h 18 3 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 25 6 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(prev h 6 7 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(prev h 22 4 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(prev h 14 5 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 60 [64, 44, 28] (by decide)),(prev h 28 7 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1fe37c6789f)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1ea3946a8c5)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1f23d4728b5)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x1288a0)) (leaf 0x1da3346584d)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1d239c54869)) (.fork (leaf 0x1aa2644a893) (leaf 0x13666527e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xcb58f240)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x13a2540e815)) (.fork (leaf 0x1121ab) (leaf 0x1508f0))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x130830)) (leaf 0x1ba354698c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x15a2744680d) (leaf 0x13b846))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xbc5712e0)) (leaf 0x17e2ec598ab))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x2023f460881)) (.fork (leaf 0x16a2b4548a5) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x12c8a8)) (leaf 0x1de33c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x17627c4d81b) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x12581a)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x20238440861)) (.fork (leaf 0x1de2bc4782f) (leaf 0x1578fe))) (.fork (.fork (leaf 0xf21d439855) (leaf 0x10ce12266)) (leaf 0x1ee35c63857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 7 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(bitC h 20 1 2 (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 106 [105, 110, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 3 4 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(inc h 26 4 (by decide))⟩,(up h 107 [99, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1da3a4728a5)) (.fork (leaf 0x11e23445883) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xb355f2bc)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1c22844e899) (leaf 0x1488e0))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x12a824)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1e23bc738af)) (.fork (leaf 0x1722644b889) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xd2d9e33a)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xee19c1b827)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1de1bc3582f) (leaf 0x106605262)) (leaf 0x1be3646b8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1a224447889) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xc3d802fe)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x640a813024043084)) (.fork (leaf 0x1622a452889) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xde1b43584b) (leaf 0xfb5ef3dc)) (leaf 0x1a233c64851)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x14227c4b88f) (leaf 0x146685508))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xdfdb836e)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1ea3545a895)) (leaf 0x1822c457831)) (.fork (.fork (leaf 0xee1cc33857) (leaf 0x13583a)) (leaf 0x3b03e0700d91ac3504c058))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(prev h 0 7 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 9 7 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 23, 119] (by decide)),(inc h 24 5 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 5 5 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 37] (by decide)),(prev h 21 4 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 13 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 28 0 (by decide))⟩,(low h 108 [107, 106, 112, 124, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ce394718a3)) (.fork (leaf 0x18624c41803) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1d239c728e3)) (leaf 0x1ea2d452895))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1822844f89d) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xce19431843) (leaf 0xe7dc838e)) (leaf 0x1da3446688d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x16a2744a815) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xcf597242)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1da2b45288d) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x1035ff3fc)) (leaf 0x1aa3144a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x15e27c4788b) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xc05792f0)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x5a034)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x14c868))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0xf7de825a)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1ee3cc59873)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x144681286))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xdcdb2362)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1822c4578ad) (leaf 0x2bb))) (.fork (.fork (leaf 0x102175) (leaf 0x1348b8)) (leaf 0x1b235c6a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 15 7 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 8 7 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(prev h 23 6 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(prev h 4 5 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(inc h 20 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 12 6 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(bitC h 57 0 0 (by decide)),(pinD h 27 1 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x19a2444688b) (leaf 0x13a844))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x11b806)) (leaf 0x1f62fc5e8bb))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x2023fc7d8df)) (.fork (leaf 0x1c629c51883) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x12b826)) (leaf 0x1a233c6388f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x114a27)) (.fork (leaf 0x13e2744d893) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xd65a5348)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0xbe15c27847)) (.fork (leaf 0x17e2c45782f) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1e61dc39863) (leaf 0x109e0c264)) (leaf 0x1be35c698c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1d239c72869)) (.fork (leaf 0x12e25449883) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xc758730c)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1322240c809)) (.fork (leaf 0x1762bc568ab) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xfe5f525e)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1be2844f81f) (leaf 0x14968b514))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xe2dbe37a)) (leaf 0x19e3346584b))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1622bc568ab)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0x1021e43a859) (leaf 0x114e22442)) (leaf 0x1fa3746a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 10 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 57 [59, 49, 121] (by decide)),(inc h 25 5 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(prev h 6 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 22 3 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 14 4 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(up h 60 [58, 64, 44] (by decide)),(prev h 28 6 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x2023846c8a1)) (.fork (leaf 0x12622c41803) (leaf 0x1378be))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1a233c668cb)) (leaf 0x16a2cc52895))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1021842e859) (leaf 0xe6dc6250)) (leaf 0x1a23346288d)))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1d239454869)) (.fork (leaf 0x16a2744c895) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xcd593242)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x2642c83903a0680cc11012) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x15a2ac4682d) (leaf 0x151872))) (.fork (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0x1025fd3f8)) (leaf 0x1b235462895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1d239c53867)) (.fork (leaf 0x19e2444788b) (leaf 0x12964b276))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x11d80a)) (leaf 0x1f62fc5d8ab))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x7)) (.fork (leaf 0x1ca2d452825) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1ce1dc33863) (leaf 0xf55e3258)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1f63dc798d3)) (.fork (leaf 0x1422744a81d) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xdbdb035e)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x2023c440871)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x2b3))) (.fork (.fork (leaf 0x1ea1d439855) (leaf 0x10de14266)) (leaf 0x1c23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 15 5 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 8 3 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(low h 25 [26, 29, 17, 9, 57, 89] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(prev h 23 4 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 115] (by decide)),(inc h 19 6 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 12 4 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 58 [57, 42, 122] (by decide)),(inc h 26 6 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1ca31452865)) (.fork (leaf 0x19623c45883) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xb5563234)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x2023f47d8ed)) (.fork (leaf 0x14227448821) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xeddd4254)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1de39c6786f)) (.fork (leaf 0x1b22644a889) (leaf 0x141852))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xd4da2246)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xee1cc1b833)) (.fork (leaf 0x17e2c4578a7) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1021c437831) (leaf 0x1328b4)) (leaf 0x1be3646b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1e23a4738e5)) (.fork (leaf 0x16228448889) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x11f88e)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x12620c09803)) (.fork (leaf 0x1d22c454889) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xfcdf225c)) (leaf 0x1a233448851)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1be2844f88f) (leaf 0x148689510))) (.fork (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0xe0dba372)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x17a2d4568a5)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0xfe1dc2b837) (leaf 0x113e2043e)) (leaf 0x1c23746689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 1 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 17 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 10 4 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 21 7 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(prev h 13 7 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(up h 59 [63, 43, 27] (by decide)),(prev h 28 4 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1e639471863)) (.fork (leaf 0x19224444809) (leaf 0x11de34270))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0xb155b2b4)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x2023e4748b9)) (.fork (leaf 0x1c22844f899) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xd619431823) (leaf 0xe9dcc252)) (leaf 0x19a3144684d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1da3945686d)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xd159b244)) (leaf 0x2023045c8b1))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xda19416825)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0x1318b2)) (leaf 0x3d06e0d81aa3484a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1ee39c63867)) (.fork (leaf 0x19e27c4780f) (leaf 0x12d653278))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x11e88c)) (leaf 0x1f62ec5583b))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x79072)) (.fork (leaf 0x15229c52889) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x12e82c)) (leaf 0x1e2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1f63cc59873)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x145683504))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xdedb624c)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1be33c4f88f)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x110e1a268)) (leaf 0x1b235464859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(prev h 0 3 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 16 4 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 9 4 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 24 1 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 13 3 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(inc h 27 5 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x15a2744888d) (leaf 0x125643484))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xb956b236)) (leaf 0x1f62f45d8ab))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x2023fc7c881)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xda19422825) (leaf 0xf15db256)) (leaf 0x19e32c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x1762744d893) (leaf 0x142854))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0xd85a9248)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xbe16c2784b)) (.fork (leaf 0x1de2bc5582f) (leaf 0x1568fc))) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x10ae0e264)) (leaf 0x1ee35c69857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1a626c49883) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x120890)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x13a2340e80d)) (.fork (leaf 0x1762bc558a3) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0xff5f73ec)) (leaf 0x1b2354698c5)))) (.fork (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x17e27c4b88f) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xe3dc037e)) (leaf 0x19a32c6284d))) (.fork (.fork (.fork (leaf 0x10413f) (leaf 0x1ea3cc5a8b3)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x104a07) (leaf 0x1368bc)) (leaf 0x1c237c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 2 5 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 128 [127, 124, 64] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(inc h 18 5 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(inc h 11 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 25 7 (by decide))⟩,(up h 107 [105, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(prev h 22 5 (by decide))⟩,(up h 106 [105, 108, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(prev h 14 6 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩,⟨⟨⟨(bitC h 30 0 1 (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(conC h 1 (by decide)),(pinD h 29 1 (by decide))⟩,(up h 111 [112, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1021f43683d) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1da394668c5)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x128820)) (leaf 0x1da3346588d)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1d239c64869)) (.fork (leaf 0x16a2644a893) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xcad8e240)) (leaf 0x1822f45689d))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xba1540e815)) (.fork (leaf 0x10f1ab) (leaf 0x150870))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x1005f93f0)) (leaf 0x1b235469855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x19a2b44e88d) (leaf 0x126e46274))) (.fork (.fork (leaf 0xd613425843) (leaf 0xbbd702de)) (leaf 0x1f62f45d83b))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x2023fc60881)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xea19422825) (leaf 0x12c828)) (leaf 0x19e32c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1f63d479873)) (.fork (leaf 0x17627c4d88b) (leaf 0x14167b284))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0xd9dac248)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1b23542c855)) (.fork (leaf 0x17e2bc4782f) (leaf 0x15787e))) (.fork (.fork (leaf 0xf21d439865) (leaf 0x10c611266)) (leaf 0x1ee37c6b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 102 [101, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 7 5 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(bitC h 20 1 1 (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(prev h 22 7 (by decide))⟩,(up h 106 [105, 108, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 3 3 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(inc h 11 7 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(inc h 26 3 (by decide))⟩,(up h 107 [111, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1e639c71863)) (.fork (leaf 0x1922a444809) (leaf 0x11f637270))) (.fork (.fork (leaf 0x103145) (leaf 0xb2d5e2ba)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1822844e899) (leaf 0x148860))) (.fork (.fork (leaf 0xe619431823) (leaf 0xeb5cf252)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1422644b889) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xd259d338)) (leaf 0x19631461883))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xde19c17827)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1538f6))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x105e04406)) (leaf 0x3d06e0d81aa34862094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x16224447889) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xc357f2fc)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x2402803004003004)) (.fork (leaf 0x1d22a453889) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xde1b435863) (leaf 0xfb5ef25c)) (leaf 0x1c2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1e634c59873)) (.fork (leaf 0x14227c4d897) (leaf 0x146685286))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xdfdb824c)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ba3544e895)) (leaf 0x1822c457891)) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0x111e1c436)) (leaf 0x1b23544c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 113 [115, 121, 49] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(prev h 0 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 16 7 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 9 6 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(prev h 24 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 5 4 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(inc h 21 4 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 13 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(prev h 27 7 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ce394718c3)) (.fork (leaf 0x14624c41803) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1ee3cc6b8d3)) (leaf 0x1ea2e45a8a5))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1f23dc738d7)) (.fork (leaf 0x14227c4e891) (leaf 0x15069928c))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xe7dc8250)) (leaf 0x1ba3446684d)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13866927e))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xced96242)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0xee0e41b833) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1da2c45688d) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x1035ff260)) (leaf 0x1ba3544a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ce38c53867)) (.fork (leaf 0x19e2bc4888f) (leaf 0x13c848))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xbfd782ee)) (leaf 0x1f62fc5d83b))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x5702e)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xf75e725a)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1ba2744a81d) (leaf 0x1438d6))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xdcdb224a)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x2023fc4087f)) (.fork (leaf 0x1622bc568a9) (leaf 0x2b9))) (.fork (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x134838)) (leaf 0x1b235c6a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 15 7 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(inc h 8 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 59] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 23 6 (by decide))⟩,(up h 106 [110, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(prev h 4 4 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 20 3 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 12 6 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x13a2444688b) (leaf 0x12363f272))) (.fork (.fork (leaf 0x104147) (leaf 0xb6d66234)) (leaf 0x1f22e45a839))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x15629c51883) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0xeedd63aa)) (leaf 0x1be344678c7)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1de33c5786f)) (.fork (leaf 0x1b22e44c889) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xd5da4346)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0xea1942a845)) (.fork (leaf 0x1de2fc588af) (leaf 0x1558fa))) (.fork (.fork (leaf 0x1e61d439863) (leaf 0x10960b414)) (leaf 0x1ee3646b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1d239c728a9)) (.fork (leaf 0x340580a012223846010) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xc758723e)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x12222408809)) (.fork (leaf 0x15e2b4558a3) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x12f8ae)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1f23d4798e5)) (.fork (leaf 0x17e2844f81f) (leaf 0x14968b288))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xe2dbe24e)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1de39c578a7)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0x106a0b) (leaf 0x114e2226a)) (leaf 0x1ba3546685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(inc h 1 7 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(prev h 17 7 (by decide))⟩,(up h 103 [104, 99, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(prev h 10 6 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 57 [58, 49, 121] (by decide)),(prev h 25 4 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 6 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 14 4 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(conC h 2 (by decide)),(inc h 28 6 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x2023846f8a1)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13783e))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ee39c6b8c7)) (leaf 0x17a2d4598a5))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14685c))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xe65c5388)) (leaf 0x1da344668c5)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1d239464869)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13766727e))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x121892)) (leaf 0x1fa2f45689d))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xee15c1b817)) (.fork (leaf 0x1da2b4558a5) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xda1942682d) (leaf 0x1025fd260)) (leaf 0x1ba3646a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x1d239c63867)) (.fork (leaf 0x13e2444788b) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xbdd742e6)) (leaf 0x17e2ec5983b))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x85)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xf4de2258)) (leaf 0x1de33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1f63dc798e3)) (.fork (leaf 0x1ba2844e895) (leaf 0x14267d284))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xdbdb024a)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xde1ac33863)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x10d613424)) (leaf 0x3d86f0d81ae34863096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(prev h 15 4 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 23 4 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 3 7 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 19 5 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 12 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(prev h 26 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1da39452865)) (.fork (leaf 0x15623c45883) (leaf 0x12163b272))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xb4d62234)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1141fb)) (.fork (leaf 0x1c22844e891) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xed5d3254)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1de39c678af)) (.fork (leaf 0x1722644a889) (leaf 0x13be704de))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xd45a1246)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1622bc5582f) (leaf 0x1548f8))) (.fork (.fork (leaf 0x108a0f) (leaf 0x132834)) (leaf 0x1ee37c6c8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1a224446889) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x11f80e)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x11620c05803)) (.fork (leaf 0x1722c454889) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xfc5f13e0)) (leaf 0x1a233464851)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x17e2844f88f) (leaf 0x148689288))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xe0dba24c)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x17e2ec4f89b)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0x113e2026a)) (leaf 0x1c23746a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 1 3 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(bitC h 60 1 3 (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 17 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 10 3 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 87 [88, 85, 23] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(conC h 3 (by decide)),(pinD h 25 0 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 21 6 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 13 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(inc h 28 4 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1e6394718a3)) (.fork (leaf 0x15224444809) (leaf 0x1388c0))) (.fork (.fork (leaf 0xca15426845) (leaf 0xb0d5a2b2)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x112a23)) (.fork (leaf 0x1822844f899) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xd619431843) (leaf 0xe95cb252)) (leaf 0x1ba3346284d)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1da3946686d)) (.fork (leaf 0x1ae2644b893) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xd0d9a244)) (leaf 0x2023045e8b1))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x14227c1081f)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1528f4))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x131832)) (leaf 0x3d06c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1ee39c638a7)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x11e80c)) (leaf 0x1f62ec5589b))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x6a054)) (.fork (leaf 0x1111a7) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0xf95eb25a)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1f63cc69873)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x145683286))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x12681c)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x10313d) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1622bc56831) (leaf 0x63e))) (.fork (.fork (leaf 0xf21dc39857) (leaf 0x110619430)) (leaf 0x1f23646a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 0 2 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 16 3 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 9 3 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(filled h 41 (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 20 7 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(bitC h 29 0 1 (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(finish h)⟩⟩,⟨⟨(up h 59 [60, 57, 43] (by decide)),(prev h 27 4 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x19a2b44688b) (leaf 0x125643274))) (.fork (.fork (leaf 0xd216424809) (leaf 0xb8d6a236)) (leaf 0x17a2ec5589b))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x2023fc7e881)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14a864))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xf0dda256)) (leaf 0x19e32c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x13e2744d81b) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xd7da8248)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0xda1ac2684b)) (.fork (leaf 0x15e2ac4782f) (leaf 0x15687c))) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x10a60d418)) (leaf 0x1ae34c63857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1e23a473869)) (.fork (leaf 0x1a625c49883) (leaf 0x13466127c))) (.fork (.fork (leaf 0xea1742a845) (leaf 0x120810)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1762b45588b) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0xff5f725e)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a012804) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1be27c4d81f) (leaf 0x1458da))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xe3dc024e)) (leaf 0x19a32c6288d))) (.fork (.fork (.fork (leaf 0x27c2f83f04007e0e81701e) (leaf 0x17a2ec5a8b3)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x102a03) (leaf 0x13683c)) (leaf 0x1c237c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 2 4 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 18 4 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 11 3 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 25 6 (by decide))⟩,(up h 107 [105, 99, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 22 5 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 18 [20, 22, 26, 2, 50, 82] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 14 6 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩,⟨⟨⟨(low h 31 [32, 29, 23, 15, 63, 95] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(conC h 0 (by decide)),(pinD h 29 0 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1021fc3785f) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1be35c678c7)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xe5dc4250)) (leaf 0x19a32c4684d)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1e23a4728c9)) (.fork (leaf 0x16a2744a893) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xcbd9031e)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xbe15c0f817)) (.fork (leaf 0x1131ab) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x1308b0)) (leaf 0x1ba35469855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ee3a473867)) (.fork (leaf 0x19a2744680d) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xbcd722e2)) (leaf 0x17e2ec5989b))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x2023e478881)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0xf3de0258)) (leaf 0x19e31c4784f)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1422744d895) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x12589a)) (leaf 0x19e324638c3))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xda1ac32863)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x10ce12422)) (leaf 0x1ae31c4b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 15 3 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 7 7 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(bitC h 20 1 3 (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 3 5 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(inc h 19 3 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(prev h 26 4 (by decide))⟩,(up h 107 [99, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1da3a472865)) (.fork (leaf 0x13623445883) (leaf 0x139842))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x11a804)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x3f43f87e0fb1e43a86d07a)) (.fork (leaf 0x1422744c821) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x12a8a4)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1e23bc678af)) (.fork (leaf 0x1b22644b889) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x123816)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1622b41882d)) (.fork (leaf 0x1622bc558a7) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x106e06262)) (leaf 0x1ee3646b8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x14224446889) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xc4581300)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1722a452889) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0xfbdf025c)) (leaf 0x1c234467891)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x17e2844f897) (leaf 0x144858))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xe05b924c)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1be35c4f897)) (leaf 0x1e22c457891)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x1358ba)) (leaf 0x1101d9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(low h 125 [126, 127, 121, 117, 109, 61] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 24 6 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 5 6 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(inc h 21 5 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 13 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 28 1 (by decide))⟩,(bitC h 43 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ce39471863)) (.fork (leaf 0x18628c41803) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1ea3cc728e3)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1c22844f89d) (leaf 0x14785e))) (.fork (.fork (leaf 0xce19431823) (leaf 0x129822)) (leaf 0x1da3446684d)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1aa2d44a815) (leaf 0x140850))) (.fork (.fork (leaf 0xee17c2b847) (leaf 0x122814)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x13e26c0f81b)) (.fork (leaf 0x15a2944682d) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x103e00260)) (leaf 0x3d06e0d81aa3104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ee3bc73867)) (.fork (leaf 0x19e27c4788b) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xc0d7a2f2)) (leaf 0x1f62ec5989b))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x5b036)) (.fork (leaf 0x1ce2bc53827) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0xf85e925a)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1f63cc718d3)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x144e82286))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xdd5b324a)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x2782f03e04007a0e81a01c) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1622bc56891) (leaf 0x2bd))) (.fork (.fork (leaf 0x105175) (leaf 0x10fe18268)) (leaf 0x1c23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 59] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(inc h 23 7 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 4 6 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 20 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 12 7 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 30 [29, 32, 26, 14, 62, 94] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(bitC h 57 0 2 (by decide)),(inc h 27 3 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x15a2744688b) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xb212423809) (leaf 0xb7d68236)) (leaf 0x17e2f45d83b))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1c62ac51883) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x12b8a6)) (leaf 0x1de3446788f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x2023c4778d1)) (.fork (leaf 0x13e2744d88b) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x124818)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0xee19c2b847)) (.fork (leaf 0x15e2ac5388f) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x109e0c416)) (leaf 0x1be35c69857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1e23a4738c9)) (.fork (leaf 0x13625449883) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xc7d8830e)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x15222414809)) (.fork (leaf 0x15e2b45588b) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xe21b435865) (leaf 0xfedf625e)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x13e26c4b88f) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xe35bf24e)) (leaf 0x1a23346588d))) (.fork (.fork (.fork (leaf 0x17e0fc1b82f) (leaf 0x17a2ec568ab)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0x1021e43a839) (leaf 0x11562326a)) (leaf 0x1fa3746689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 2 2 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(prev h 25 5 (by decide))⟩,(up h 107 [105, 111, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(prev h 6 6 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 22 4 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 14 5 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 95] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 60 [58, 64, 28] (by decide)),(inc h 28 7 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x14622c41803) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1b235c6a8d3)) (leaf 0x17a2e45a8a5))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ea3945a875)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xe75c7250)) (leaf 0x1a23346284d)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1aa2744c895) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xcdd94242)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x101133) (leaf 0xba16c0e81b)) (.fork (leaf 0x1da2b45582d) (leaf 0x1518f2))) (.fork (.fork (leaf 0x10216d) (leaf 0x102dfe260)) (leaf 0x1ba35462855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1de39c71867)) (.fork (leaf 0x15e27c4888f) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x11d88a)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x87)) (.fork (leaf 0x15e2a4538a3) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0xf5de4258)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1f63dc79873)) (.fork (leaf 0x1422744681d) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xdc5b124a)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x2023e440879)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x2b5))) (.fork (.fork (leaf 0xf21d432855) (leaf 0x10de14426)) (leaf 0x1b235c6a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 15 6 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(inc h 8 4 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 0 (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(bitC h 53 0 0 (by decide)),(inc h 23 5 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(inc h 19 7 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 12 5 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 58 [60, 50, 42] (by decide)),(prev h 26 6 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x19626c45883) (leaf 0x12263d272))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0xb5d64234)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x2023f47d8dd)) (.fork (leaf 0x14e29451883) (leaf 0x149862))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xee5d5254)) (leaf 0x3b06e0d019a3286208c)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1de39c5786f)) (.fork (leaf 0x1722844c889) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xd55a3246)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1de2c4578a7) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1021c436831) (leaf 0x108e0a264)) (leaf 0x1be3646b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1a228448889) (leaf 0x13e84c))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xc658523e)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x14620c11803)) (.fork (leaf 0x1d22e454889) (leaf 0x14e86c))) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xfcdf23e2)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x14227c4781f) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x10215d) (leaf 0x12781e)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1da394568a5)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0xee19c2b837) (leaf 0x11462126a)) (leaf 0x1fa3746a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(inc h 1 5 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 17 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 10 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 56 [54, 64, 24] (by decide)),(inc h 25 3 (by decide))⟩,(up h 107 [108, 111, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(inc h 6 3 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 21 7 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(bitC h 45 0 0 (by decide)),(pinD h 14 0 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 59 [51, 43, 27] (by decide)),(inc h 28 5 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1e639c718c3)) (.fork (leaf 0x15226444809) (leaf 0x11e635270))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0xb1d5c2b6)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1822844f891) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xea5cd252)) (leaf 0x1da3746684d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xd1d9c244)) (leaf 0x2023045c8a1))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x15a29416825)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x105603262)) (leaf 0x3706c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ce31c53867)) (.fork (leaf 0x12223c46889) (leaf 0x12de54278))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xc2d7e23c)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x2102202402803004)) (.fork (leaf 0x1622a453889) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x12e8ac)) (leaf 0x1a233c66891)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1e638c69873)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x145e84286))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xdf5b724c)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1de33c5788f)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0x110e1a432)) (leaf 0x1f23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(prev h 0 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 16 5 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 9 5 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 24 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(inc h 5 3 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 13 4 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(prev h 27 5 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1de3a4738a7)) (.fork (leaf 0x19a2744888d) (leaf 0x125e44274))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xb9d6c236)) (leaf 0x17a2ec5583b))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x2023fc78881)) (.fork (leaf 0x16a2b4528a3) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0xf1ddc256)) (leaf 0x1be33c6584f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1ee3d479873)) (.fork (leaf 0x1762744d88b) (leaf 0x1428d4))) (.fork (.fork (leaf 0xbe1742d81b) (leaf 0xd8daa248)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xde1ac2784b)) (.fork (leaf 0x17e2bc5382f) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x10ae0e41a)) (leaf 0x1ae34c4b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1f23a4738a9)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xc9d8c240)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1762bc5588b) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0xffdf825e)) (leaf 0x1ea3646a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1be17c2d857) (leaf 0xe45c124e)) (leaf 0x1da374668cb))) (.fork (.fork (.fork (leaf 0x1021041f839) (leaf 0x1f63cc5d8b3)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0x1021f43a85d) (leaf 0x116e2626c)) (leaf 0x1fe37c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 2 6 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(inc h 18 6 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 13] (by decide)),(inc h 11 5 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 25 7 (by decide))⟩,(up h 107 [105, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 7 3 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 22 6 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 111] (by decide)),(inc h 14 7 (by decide))⟩,(up h 102 [101, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 62 [64, 58, 46] (by decide)),(inc h 29 3 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x129e31284a0894b1d4450487548947207c41082a489431d7c3ac82c8893707fc40a82a486270c4c1e04497864a12561f383b888fb1f3c23e448184161e7423ec7d3059111ee2aa88210a7111e62e889f30b9511de1f483b888eb1afc438883288e31dbc3b982a488df255c0d389a50345082e4ad879904161e721e6c3cd0c3111b6122840088d7372c6ed43b3876630ca234c3b31861119e1d98c2e88cb0ecc6164463876630aa19cc339169d118619c8b4c88bf0ce45a5442f86722d22216c339168d0d061a08b4088570d0459f442986822cf2213c341167510961a08b3886b30d64591442386b22c82210c359163d107e1ac8b1c883b0d6458d441b80162c4a20cc3ad1581105e1d68abe882b0eb455e4413875a2aea208c0e9153d0e3e1c78a8e881f0e3c54643a5874a2a021d7c3a514fd0d1e53883af068e298a206c3af14bd08be4a6822e81fb252407e440991fe124c3114407922e1b5c430440385fa0b12200c2d9058d0ffe2a985ce87f3174c2a285a087ef147c290896887eb1af4438883487c31af443886ee879f311436c8c468767309c0008c28875701d4038438d952e2a641bec49512a9022e045895686b32c5c17f8b1886832cd459b8556867b2c944cf8b2686732d0c1858b4481d72c14581899915b5034e0698aee8017002c57f8aef066a002c1bb83ad15fe03ac5588ac115a6002c1d680e915fe03ac5808ae715d22b6c5678abf07662aba19acac5132e2b1a075caef154e2624554400b879e03ac1d68ac306ee2ad41d58aa5071e2a5419e833906820d641be8335001637646eb8a248017002c5194335866a29021bec37d14950d661ac8a5886830d045344339867229e219ec38d150d03ae1d6837701d20e3c1d28ad715b22b1c5608ab115662aa45508a8f15020f841a3833d14c2298c52e8a5101d6293a1f0ca7109ee29b21e7c3ad06ee03a45758aed15b60ec45698ac115660ece54f8a97130a2a621d8cadb158a264456343af875e29341668a4e875f0cf452843ad956e0c1c55c437781d20eac55140e9875a0ebc1bb8347067a29cc53a8a6d14c2298c52e8a5101d2293a1d7c3a515050eb61c78a9087570eac1d2838d15090eae1c78a92874b29ec0018a7c871f2a2417b8a8a871b0ce41bb8a7686730d0419c8a6686830d641a08a5686b30df41ac8a4886fb0df41c68dd71baa288a1c6c00b14610df619a8a3e86ef0ce41a38a6486730d0419c8a5486830d641a08a4686b30d641bb8dd51ba628821bbc00b145d0d6619a8a3c868f0ce419e8a5286730d0419c8a4486830d041a38dd31ba2287a1a3c00b14590d0619a8a3a867b0ce4521833d0682373c6e68a1a8683002c514433d866a28da19cc339067a37446e78a1c867b002c515433994720cd64a68a348017252451340098012274c00543238012274400543218012273c005431f80122734005430d801227140054007801226c40054005800a25e4003430b800a25dc0034307800a25d40034003800a25cc0034001800225c400142ff800225bc00142f7800225b400142cd800225ac00142c9929e252c4b242bd929a25244b142a59296253c4b04299929225344af42978016251400442958016250c0044291801625040044265801624fc0044261801624ec004425d926e002a12cc9350015095e498800a849f24bc0054249925a002a11dc91f001508e648e800a846f203400542359016002a110c8090015087e3768006842f1bac003420f8dd2001a106c6e7000d082e372800684131b8c00342078dc2001a102c6df000d080e36e800684031b6c00341ff8d5a000a0fbc6ab000507d6354800283e31a9400141e38d3e002a0eac69d0015074e34d800a839f15bc00341b98ada001a0cfc56b000d066e2b480068333159c00341978aca001a0cac563000d06462b0800682df157c003416d8aba001a0b5c535000505a6298800282cf14bc00141658966001a0abc4b1000d0556257800682a712b400341518956001a0a7c4a9000d052e2538006828f129400341418946001a095c4a1000d04a623e8002824b11ec001411f88f2000a08ec4770005046e23a8002823311c4003411788de001a08ac46d000d044e2358006822311a4003410b88ce001a083c461000d03ee214800281d7109c00140e9884a000a073c00708460012072c00708420012071c007083e0012070c007083a001206fc0070836001206cc00708320012067c003082e0002066c003082a0002065c00308260002062c0030822000205ec003081e000204dc003081a000204cc4010011025e1ff8008812b0fe4004409387ee0022048c3f50011023e1d68008811b0c3400440798616002203bc237000901be107800080db082c000406b840e0022034c2050011019e101800880cb07fc0044063823e0012030c11d0009017e08d800480bb0464002405b822e001202cc0eb0001014e0748000809f0394000404181c6000201ec09b000900e604c8004806f024c002403581220012019c06f000100be0368000805b01a4000402b80ce0002014c0650001009e0308004804b00bc000402380560002010c0270001007e0028023000d00760028021000d006e002801f000d0066002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x2c12052c7eb082a2bbc19a841515de1fac05283a515c22b2420987a7071a103c1d787c5081a296c4be8a5c866b2b6c56f83350749029656280a5158d09464ac866313f2199a099c13312a1092e12582510531207605980b10531203e33a849309b516c622185b08bb72e142ed8b86901b0c7414c480b8012102a218c2cd0de6116421843ff8ba60ffa404c47902de175c16447c58f8a29ba20ac41515ed1ece3d98d9e8fff1ecc6ce47eb882a2be21c6c38d15351e9e3d38aaa8f43255c04481f303391e664ad86c10fe61e62173c95b05ce1b043d04267992e099c64c47d599ce1f5467447e7888e1caa3f2c5e902ea0b243ebc00505791f4660681ed18151f3e5f08bc117911f3664b876119311f2e162898f059d1e4e34886608d2b256c16c828c89c712843c982c8898f23e447a8968892b0b2c4dc82c488370dcc4dd836a882f12544ae441187de06721d8c2d305ea0b3a1d6c3a306e907b634a895903da255a1bbc959039607021acc18b03120a621a0c54312a90cf616684308673255431089f10c390aae4aa88fd01d3150c30c40d385560a9c4b3400b867a1f2c19c8341071e2ccc1ac84170822002c0748377075a2c4c5818b15158a0ec40698ac7160a131c54c40d3953e2acc0698ac7160a138c55440d395822abc55f8ad515ce034c57d441188222b3c20d80eb15c5105e20d80eb082e2b9c57e800b16291f2e5a88b5a867b2dbc5b687cb16ba0cf45af47cb871e2cbc215846108472d445ac438f88461f2c20a8afd071e105c57447cb9622105457b8aef161e2c144cd8b02882b0e3c5728ae307620e961a38aca871f0d1c2088ad0868f10543e587cd071e0e943e283468f9b0e3454e47cb8f4e2ab23e2ca6b08ba29b23dfcc19000e306a3decc53000a31523dccc610dea318a3dbcd17100e34623dacd71113635ba3d9cd9b0e7a36623d6cdbb064636f220ccdc30012371220bc41115aa10643d383771561104620b87ad071a10423d6c7a7155d06760ce89568f57255447e87a98a9618623d3caa701162aa23d2cc91194a329c64b8c9919162704641404b888e2524025479f85920c1c15e47978452092c10847958aa617323c9c6bb0e591e463f787e912d11e3e22882c88db7187c4aa42e385c60b6436d84da86b735541ad8d568f1b085c10488328f171ddc244847e8f13155c045819c8f0f1cec3c2c4b5096e0a923c0c48f05ee1ddc24c856c8eff255447f861a8efb25540c8816d0c3504664aa81190592065c0cf861a8edb172c0b7811905911dae4ad875514221e7a3b3c835140a20da3b1c14b02ae141a313c62b0c4e13fa3aac79712b5185e30b895482df171c0b785ca8c5718ac31784a08e9709ac13482bc8e93020415e474792ba239450888ec834f069c4ab4745877a25723a1c29b00ee0a7a2cec59d12a11d060b681970b911cf648789548e7714240a087398a260b2239bc10d033902ae05380ab05311cd6197832d05311cc61bd838512cd1cbe3b5876d0591050628481410a091c8e3cc895a8e3b0f2c18c83c08e2f14a429589688e2721cc437886d10e20b24291852512d11c066aa88751aad1bb63ee87e305911bae1b989bf06d906ce5e981b317a91ba624484d68beb17d42f889688dcf017415e46e59b420fc46d146e192b219ec37046b189420b24358872a84c70e6413146e38b9e276c2e646e192b215d425c86910a691b7e36685810dbb21dc43e89688db7123c4ad46ad97162e82355c5150a2e170a131c22d04c51aa64ee850e8d4f25642ba866a8d4b0c941cc836a8d471e844ad46a1915e193a34fc6d71156139a34ec3250d370e6c1b5469983e207dc39241c1838225621aec35d12cd1a364328a0910d11a0e2bc85410a7119fe26484cb0a11193e1b589c706dd16261cc858889ef139427b84de8c9b04ac0a7850a8c97360c18f8d848c9326ac0e0464792b2079c293464586320efa31ecce7055e33a2319cd551aae220c44282c88c4b0b2435d87a08c1323a44ff88ee8bf332e466745f39a460c3469245d59b4a17522f7c325077115ae18c83ba8ab315ac2ac88668bd71b34164455b8ab636ba2eac55b1b590a26144895a8b8b21bc4368968895f15cc2aa84ae8b87245448889688b831a4434c852712ad163e2c7850a8b7f083410b87228b6319ec25c84d88b3f080410187228b1f276c286458986220daa2c3c925122a1a4c49c45858b02218443f891512d1160e4a8859d032e166a2b5c56b12a116064318a1910cd15662ac89508adf201c22d85308adb12d423f456b8372066c2cc45698ff20b1a2b3c5fb0a710a2614489b30515159616484a10de21ac439445638aea1a342ea85ce8ac322cc1b5455f8eae277c3aa455d8e4a2834391455b9b520c846d5455982da05bc2cc452f88b614ba29bc6090c0e0a92290c77b0a4114d633289ff0cd514ce3ae88930e4d14c628289e90a0d14be34884b90a0914b633d84b909ad149e4ac8181037d14863bc82a48a3f1a144aa450382aa066416445018b8e27d42e444ff8eb61d744b444f389ae27a426a44f192a2166c4fa859889df1fe416344eb97a606ac5ea44e78e9e28343a644b38d8223ec41841c383862562240c48112b506fe0df895889630b2425086cb0ea90e761cd839d0b8d12be17f86030a7e14e2256c5550b8d12ae15682a9057912a615583df0539) (ReplayFast.packedGroup 6 0x84c1084963807602b40184961845608424afc95d07d20ee44a9c187030a0a624a7c21504212536347866f0ccd057e0ad815f0955252e084830e928f056c0af82bc928b02d44a1c2fd05a123b61e583c08e3f1c6c38f88309197079c0e581c680872544021815f026d231e260844885d70bac3f9895a9183094c12a8298917f206440d82a49177206436886ae83ff07fc0fa8860917333cc67a863d19b632f466344659a66343c23248b799d633f245accc319ad22ce64e8cb0915f0f3c64348a198e6321a3dfcc7319191ee63df87b88fcb2f645f547d197b22fc22b6c56d17891ef65d88bc48f6b2ec45e5442d885a2e82135c26b16f91ece5b18b7c8f5b09ac5bb479f96c62dda3bdc77b119633b23bdc463118e3362231c46311823312231c427117e32ca213c40f0fa2327a207c3cf0f7a32221e7c3cf081e109c2318c3c879f0f3c63a440f8ef6103c45d8c028ef71a0c45c8bec8d071a0c45b8bda8d0715b445a8bc68adb15b44598bb28adb10b44578ba2885b10744508b8c883b09ac2168b7887570bdc1d5426b884a10745b2407185ee029c03a817f00e109a613587650ed209a43cf45678bc205c43f243fd8afa205417f85550a86159a1fdc77b090e0bdc302849f0ad90fce17f881b0c0e1a0a1ebc3f307ad08ce1fe823283fb0ff40fe417b87fa05ea1eac3fb07a90bbe1fd82ee83b30fec0ec40ff87f603fa1a3c34711d90ebe1a38af3075e1ed45854425868e10943d68af48c97192c3d948d191a21eca474c64b11d1250646888e8927f354c6b0493d9aa2358249dcd531abd24e66a88d5e926f34e46a349359a723512499cd0708d124c66728cf8925f338c67c492d99ca33da495cce319ed24a665c8cd0924f32ec6674921992632a248fcc951951247664a8caa9237117c63f43b397ee0eca487cbf90765240e5e88be292032ea45de400b80162e62477c00b172d23b65798424868f23b41a38acc91db2b2457044199b661062230cdb1083110ae6d98db6884736c46db40a5814a2e02206c0a516fd002e052800b17050e3e2068b66814b23b42118461085602941c78b3091db10345b548eb881a2da220ccdb50831156e6d3855a8f67365c3d948e99b2a1eca3ffcd930ffd23966c887fe8c9735b432548d19ad6192a3e2cd690f891ede6b387c48f4f35943d344699a2a11a2233cd1308cd17ce68885f30f6e34722f9c5f31a51232e66a88c79982230665788bf99361f4664287bd879e31c222fcc4308bd10be620842e885330fc21447b99876109a1e7c4630f721ef461c83cf18911ef63de8c568f731ee463243b398120eca20fcc07083d104e60284128f7f300420744639176118c3df8bff0fa2303a3dfc7bf183922ee5f488b997ae22de5e188b5975e22ce5cf88af971222865ba842d883a2d82212cb09075d10763da88a1085a10945948b07083922865a88b528f6b2bc43d6cac915b90e3652e838c88d7296c1c6441988d610643d68dc0883310646e4446b88d61ed43d68dbe8f6b10646e3464b8c9636043da8d768c97192c6c547c58f8a35fc3da8d748f8b192c6c447a78f4e35f43da8d728f4f192c6c3446988d21edc69044698be634b2233c4670f6e347a233c5f31a55119623287b71a3511962f98d2688bf117c23283cf18a111963de8c5e88bf1ee4636442f885e117c1e78c4e88bf1ef462e442f8f7231aa214c429085e0f3c626442f8f7a316a214c7b918d1109e2138429079e312a214c7bd18b1109e3dc8c6687670ecc21387d1182d109e3df8c24883f11a420f87d11829107e3df8c228827119c20987d11825104e3df8c20881f119420787d11821103e3df8c1e881b103422f80a5165a10a2206cb5116ad0ebe1d7842f084e107c59543af96a22d521c6c4130f4e0e3420783af081a1f122a6c54d12a922466bc88ad1af521fe40d85430c0614e2076c2ff021203b2173c2dd05cd121616e895b11f60b9a23fc2f7090a11fa3cac5d30f2921f640382ca8f2f00043cb431785fe0c5c07980ec81070bdc04e808300e11e2e17b84b50f1519164ae83cb0c891c5e17b808700e11c4e436886f0e2e1c4a43cc2f700ea01c2374c4bd0dd1161e40382c4801300242c343f987f225420fdc1ed03f521de23b895c87c300141f0447b85fe11ea24bc49712b9216658285191605212614f89b70541208615189870539188626c89e309bd187e4aa862113ca187a34bc697001222c44028938895f208425745358a6a25621dcc3b912b90efe1df895c8c3b18744aa461b8c36255241fc62112a9168e2d18950850b0a144ad46af80021aba18fc31f11751bbe1908920880b0014377432386461012333c66712b1198e33189588f371e6c4ad4211800208423cec79d12b511ce0018472861f0bfc0764287850e256a146c28d12b50c36186830e85170a2c4ad4571861615c2414c2f700e100c61668030827704ec4a84135826a254209bc13712a104e609c89508a730bfc29c41a18342255a0d1c1a312ad06960d289568b3316644a845a18b4225422cdc59b12a1209e1918932904723a44ae47eb91da2572334c66912b119ae30c89548ccb23ac4ae466191ce25721ddc3bb12b907160e2895888930bdc23f44218cd6256220ac66512b1102e3308958874b0024205433591321cf44184047808e11244a840a5884202945868b030a32))) (q (q (ReplayFast.packedGroup 6 0xf3e2358a5d071a0f3c646442994ba10a2341c46b071a1a0c5f8442f94ba10ba48dca5d12351036235840c871f11ac1c7426b871a11ac13540a588d60292231c38d14ba11ac2318cd6881f11ac52e838d081d22be1c6846b14ba22ba2b6c46b071a15b2213c38d08d629742138cb08f5b0e3423587ac96070e34235868317d510b6235838d08591076235838d08391096235838d084903ae235838d01d524060058900928322444a0464b9122192a474c89111d11f1644887c48f6f22443db4937959624da49acacb1269119e564846688d32b24684846896032b2c69a44bd959634da1f5c4bd097e0a92182c7f7104d07e61f58397060a07e41d24aff821a0c3a57ec29904560a6a013c133004e04e257dc95b04360b6414247938f26256257cc95b054a2bac35a872295ef25441c58133008a01242794af58f9e2eac5da4af381c2113c39d462d8c6218b41644af185f20b12576c2c912de1b344334a69915a0daa500c6d314d11e763cd8a010f392bae3ba87770549296e47d8a5a856f256c255828884d3325c1348c988563116c455874c848f0ac415b896684830904123829895d30b741654ac7960a14645814ac5958a12ec56343af92b632fc31e83ae95cf25bc408868c95cb20444b7883695c72564570c1e703892b7e3808d5a95bb1afc1644ad98d0a166a445cd551116355a56bc38d08d6107435685da95ab0e1c569c36d13960dba568c267191631bc63b4ac38ab623942ea8ac2959f1bc437982a49583091417082c691df19cc4aa400b88d623bc5678b71159a2b040054acf881a002a566c16316b92b2e69788171a6111ae592854d164d0e361c6844708d52b2668687f91a152b0e6dc841895830e3c0524abf8bb62d7a55ec0af149122364ad84910fc61d52094c129024a1412445c88d11160b2203cc08d00f20a7a55dc75302de1282410c22705522082548ca9110d12ae62a48ab78d6e20c255ac03b00612ace4aa85490c36073c4194ab18a2610fc5148aaf93c21362556c5150a2e25a2361c95b0d86124c39149e393c61a8a555c37d09260a22554c2c908a21cea553c2f9100e12845218984954b255406f80e30a9226040e786da95471cac3968447113604ca550c685088613ca54fc9511132152c2784a9d8a2a1a0426f4a9b8d021a1c27f4a998d12070a0ccc66b03321872519c9550d0a28ca54bc03f00612a5636982a49527174c2a985c88beb06442e4407d900a0fdc3fe85f508e501ce03e80729523081c4304a8f87b60f0c1e0451d8a3a146c4b44a8d87020db2545c24d15130be43e54a478942291c1644931996a333466f8930950f128416486bd0e59296e408882293b3296c39645a387ce0f021fcc9510ba615141fc89d90b4501ee03d8072950b25640f381be9507051c0aa85069503174c1644a7f85fe0a92359c6b30d5d29f60a7812b0a0d29ee6a58d5887a30f4419143af998e0d1e66d8cee81d70d1c07583ae94f331dc6454163970a058c5c34a7799ce0aec6744a758aa621a40dc85ce94e734f46a54a7192aa256c0a884910efd29be211846094db2e142f48b868ddb339c3768ce894d7052c095879c82a305940a8879c82a71a8c0a9872294d31ad43574a6782fa05fc14c4a658ea2281c3a94a6388a21d42530c53f0549297e5c285e1170d297661a86c5186d14ee360883a8a7314ec29c4a43900e11442524931926222e44998d03126a119c5214a5b93b21caa52cc80708b61d4252bc54910e620ba52ac48b0549294e29c82a494a3066c36d4a4f99be33ca039c0731051293612689fc83df25640f781be8a4f07a42934a4b89420b24365875694930b741634a478d7a1ca2522c59b02221682521c9391a6e28f4520cd41147f35346ad4a3d92821edc2ad88e50846175423049bd859626f416345738ae615dc1524a3b976a2f2251cc72714021ca2224c48b089128de1cd836a946b116c34f4a338a8a19aa518c487089128be05782dd059528b6418819b107128ae21a833c8e4b143c4f385088c4b1b04089c72502261cb2240c95b090211f42488624945310fc28984dc944f0e043754a258a2212742854a2387020eb2510c95b0d8224343914a1f87260dd250ec7f10886282250dc5130a052826249868509ad281622785cb022a14224fec3a306d527de360854b066926ce33d89b293eb19ac0a886da93db144424684da93cb25bc4c0489d870e25442a5889d106d277e4cc829a93b7256c486879885c70b8428882e293a719cc35349d187720fa44ab47098e221c2441c49cf815202b414c49cd915a0dba2ccc83712de042c08a8598938b06844d081a29377061c0c288c0937306044b949b78ce626ce2ba866c936322b41b7496d879625b24cec951026a267409d421992b60864154828c935f22b41cc874c934b205c1b649a3921a25524cfc4390679266e2bf857d0549266604580890a091db63a6875104061db24cbc57b0af20a924c8c43b0679250e40e8942931f051c0aa850a931324343608832930f123c28884da930b0b2425086cd0ead260641c88370d7a25fe2a482c8841b20dc106883092fb204c40a82a492f31adc357497792b6124430e81650f3925d61bf836c92e702bc465497182fa03b24b7c87110e60b2223fc49908fd069e4ab81a51316069a4b6c73d0cc1203618d880c92d7022c24f829c92cb) (ReplayFast.packedGroup 6 0x256433a825098171b643a94c0992b217fc1284c0781120a6a602c41317ba2fba2bbcc970aee3262601c3af0be50a362558821053e01fc15e4039850a00e41464c018bc217225ffc95b09262ff218bc10d062d104e49b84128f7324dc3dc441f926e107a487c937121d0ece49b83b2881f24dc20748af926e22ba213c937084d2ff64ad88ff0e452fee14d829d05f6034a479c8f3155906560ca85c88c5b18b40d3405d853e0a7440386d90ead016e02e805b02712fe605d82c6927f352422f8d4d127e2c143808d5a96cf25542498b6697ef25640f381be97e30f241914a41972e08340e782c886e30c441c08370924f09341d1864e8f4b31dc64887a5123a32dc4938ccb1256337c5a68cf312722d6c5208b0497db12e433a866c97d723f44aa4be988aa2ec25f1c62d12a92f8644d837f0ecd2f6e1c3836c931b2564571898d150917de5c285f7170d2f0e22d869102dd22165ef8bab0f79218e2ba8bc306d921864308a1510c50d7e6aa8d57110a0d7a5ecc955091618143354bd788a6175c2e54bd1893e14125e5c1ed03892f1e344866a978b07a40ce4bc3870e25425dec6030c0a0a925c9cc970e5e32624eacb2913aa261a294c08905fa0a6a291c5230a5218ca49bcbfd0d122fea052c937014a26a45bd40a5814a2e4a4d4cb85170e26a45b8435f9aaa0d7c6ab4bb392aa23f43354bb1897e267a5d7c8bf14a52eb64aa85ff11fe124c2a686750cd52e8e2a586c1174320bc50a8830973f22b41b54b9988ae0a9204ec09d07552e5e4198a03106d1806300895482c3130426182a482bb05840ae8966972b1bd41634b6792aa23fc342860316cd2e0e17c8b82971b2d7c3d98951171e2e440b18b710f3d2e2e4ac80af039619264ac864903852e0e11e8b828a4f149c4ac47d599de33c43ea8cd311692e2616f896697070b641674b6f815e2b02594c48f0a22137256ec8fb12de2b94594854715b92d5e193832915e5264e4ac81c113260712481c90317822f325aac7350771277e47e8830926b255447e89f4829f13640a784d6920b17144b48905106501f6228807c92670fa44ef44bd926612f2234c469097910a623489348827104c214440d881a2e4a49bc0a5172912f625e893688bf12f46a1442f885e297422f8c80961310bc63e4b07885e31ea233cd0508cd2bce05b8b568d131a244aa4ac981be2d5254cc0cd160d25861258299101a25824bbc97712a9296e3f88b6e820703bc0814a5992b21a445644a4381be2bca500c6f11401274e52d895c93a319d454c497585f229624b2c2f91485253625c868f0a2a142244ec37f1139239e4e98958918f17fc4ae860113a122ee4a689588ed31de445d47658bfa122c463474b92ba23ec40888e6862b0c54115894e87a709144ba409f8e7a0f4a02ac055013d090e121832712c915de3b2874b0ed22c221b0c43b0aed0d7e1b0835e97030c6c10a87968f3b1e744ad4b7f82fe02dc38b4b7d8bfa126424188c692931cf44618744843b1b144a4821c8f6723ac3d94b79816a0b2a5bbc951088622642784b75864e0ca414c4b738bfe19825b7c49316d12db621f872a96d71cd41084b698d8224343d14b678a7e19aa5b2c95d0ee2245c52d4b6392aa124c34287aa96c30dfc1b64b5b9a06119a5acc45b0b8d2d5e05c829896ab25bc2a4883296a72a44164490b9216209a2e8c115020e17425a8c1ed037d2d3e0c085a2969b24cc49a409f813e2ad25a5c41d085a1ab40b18b70960333bc2f9cb0119fe17ca4e2c9c512ad2d2626d89d509b92a062eb8a8095bf2b7c3db4b47920e209a4e0cc971382326245bc8b708c91c1e3838c6e968b116c3a84b4397922f7256cc95108862b625a0c0b711812cfe3db8a41897a290259ec8fd107127e60d984eb12cd17362a988ab0b9227e42e64b3b87d21c7259cc81112de21a24b0c229129d1cde19389608aef15dc218435d92ae0fbc39b435b9aaa355c1ad835c966f2f4c3168bd4963b25440e5813491070214414409d813a027c14c435f86be0af44418b1c966b33cc6ad8d031a9a119c599c4bd1a812cc633b8895104d2cbe045898281ef255407980f712a219cc3354b2d8a9a20ba4dac557061d260e14f89b5053903d607980f510651b9e09c80270dcd0a1e4ad828d13060a1a4f9c6d9045a219643589f310c92cae044829e965323ec40889ee964f19d424984d6964325441c38b2093df20cc4f78838964b1f8c4b78b2380060ad415e4b21808a04ca58fc8ff0cd52c7600182c8963723f447844079156101a55bc2a5117e2ada58acb1512a92c664aa80f511fa19aa58bc54d026d19e6339867902692c562ff87aa8207040c1874b138f9a3282089c72d0226083c16441838306255a588c95d030211da0bac7f9059d05c65c28b8702e205d415e4b0f81120a6a39cc5110e712c36099805f02692c2e22d850892cb08ac4b249b78d2226da43cc08710f115ae4ae83cb0ad5264625d84da8af7130c2bd845713212a5645584ad152a139a19ac6b706692c2618582c8960f22fc4bc4acb8fda1fdc4b446c392b623fc3614a3d8d8a2b3c35749e392b6278c3cd48919122353c49f8adf14792b2625c8420926322445648acb194e32dc6508930960b224451e48d191222342499cac9126511965658ac908c91e9e44887a68be72b242f948eb88d623aa3dcca5d0f71)) (q (ReplayFast.packedGroup 6 0x2d34665893919be2c1269ac6ad176d34ce04089c49a631d0c14d822f8db208ba697c69116b134b635687bc8e9312ac3a44d2b85fa02d424a48b38ffe1752450c8a10aee22ca694cc791915349e39c808b0a1d349636c874e9a47328464c8cc69a43009c15e4cb991f632e268fc5c311e129ae2888a6b0a1d34764b788669a372e145c38171060e32ba59acc8b12612c1659a8b0495872ccc6c78ac29a33336c580474985460a7c112874897df2fbc209456d95b62bbc563856c958735346ad87b715851dee33a877a96a729d45a94a3f92722ccc51f8b04993b128464e4d17887e1c9a503c47d14960b242508a070d76101252ec6c111f6054a3eaccc919b61f5452e8cee8c57058415284570679129e31584a693f7127c3b248af8d221e4c4fd8414881f22bc20788b304ce31ba68ac1610281344e45088b29a23081410086a29a1f1f4c3ce4d0d8d7e20ea685cc2112b91ea64aa890d0f5134265e98c5517a9341e08a84d4946725543428a3312ef25dc1644d058d9a1d3a681c5570a0107a60f480b5037d2f165e289569a0310f4289862090130ffc164844f101133fe05a8c7099fb08243aa41ef92b202d40f74cf992b230546064cf78e721882676c6c10ea9149e05a852699d725442eb843d0b39339613f8c8899c70b244b781970ecd33065b88cc099bb042c26d4cd992aa124c1554cd7892603a648680e899ab1fe41634cd1807e2a5c0a1813699831eb46604ccf8f8a2b0a646c49319192f2e4aa890d092615240cc877f0d1219d45e585f4998b20143fe85c498c7030c631493f8c961ffc49f4cc394ee0af415acce7056a33a2660c6ad157e119265dc0e11551318e06081329647339c6748a7716461bb2080c10118c532e63608722996f037c071854915c932d635f87e499671ae436986ae8bc317842e64cb1840e27720b7c95501be039c0b781ed038a18b43448616995f17842f482c8995b1a445124cab8e72290c22789e793ce143a654cbd317b9328e39c84da993f041c08a85ca993b28e421f84e299371fc44aa849309e610fc0cc8c5b18be1aec4ee82050f452efe3a086170beb067c2fa4ba9900e26620a8c20b02a20b2257cc7f115f12d265a484dd1737111c09946a98d520b225c4c6030c0a2be25a5c3a117112b164ac81c903ba0712440c8af116521ee43d888112d129be102886693bb1d4c4ee8756933f115c4cf41df92b207240ef81c2871b22dc1c68a5d8c7a32f249fc55b0baa29ba49bc5970cd5239647285d48f4b1ce4276816e8ef7124c50e8c9302651b9665686e50f4911ae372893e88cb2e6c5628b4a871b32b45628b9b126e119452e838d08d61dec67e48918dca2242498ccad0dca24c256bcb9b158a2b5a582c6e5160922ce65688b2879f2e6c5628937079d1a0e5628b9b0d0524a665689288bf332b42fc426b958a09aa231ccad158a2e6c49b8462915f2b145cd88ae8adb2b145cd856c8f5b2b143d64b03958a2e6c581442d958a2e6c216441d958a1072075cac501d51ab65cd86ac92032e6c480400b9736002c5d48bbe8ab71b942ad45d58dca175264cccad19692e9e5cd8ba6974b2e6c5d24c97995a32da5c4cb8912ce325617982ce99271fc422384d6991b1fc451046a98d9a26144ee87528a171aa428543db887e11ca1e1c95d07860f6c1df46278dae21aa253c627094e13fa644c95d077e26b41dd4c8789ae13141624c8589721ce42704c818416314a4cac2c7132a0b3a63fc20b0a0531f62a98873141531ee0c1818104a131d6079830e98e720741624c7185fa0b12512c4b91002289455444278d121922207cb9b195a2b1420788b31382109a561c6e511d22b0a636ca6712e531ae2a68b9698d3150c4ef4a2b88b605043b6444b889628aa3e8c7d108252dce4ae88fd16e5319e4a880f3071604ca632c73d06761b0441c433f86760cfc1424c6381de0c3a4e0c9c119051b96372895698c32f3c3e74c5f92aa1d643af84a118bb123462dcc5318ad31664cd86910cd925b61e5895d0e7a25b450c866498af136c4eb84de94a3073c5284c558362255a281c611101e135c085850294c310dc5304c538cd6140c30e4c5181e6252a5cec95b0d76308a5cdcb9b03062e725e6c38706d92bd65e08bcd15e9313e4ae83cb077531364ae83e9139325744e483b898271fc46094c4b901a0db2624c20318761b341f04c3988b630e2623cb331a991f964388838888b1f943dc4049888a01244a84071810e01c2622c80d06d9310e43889ee98831b343a9498b8542262c15142038406085c43241ad97a606b45ea4c3f83622eac5ea8bb5168530f64ac81e9016a06fa050c1e9039602840e34c3b840a087c4324c39900e0be445586cd10ca085c3a74c3781f204da61ac54d106530ce44d836e98630c641e94c2f87d21e82616c31d103930ae3fc82ce98532b145778ac70839109656284248c032edc5e488848307060c3008958877b0fa41de4bc581122f12613cb07191d308e4ad87f1184530964ad82cf0fe6308e249875498430f2c18c856b135a0efa60fc2dd183b028c1654c1b97ce19645f24c198532021c14d49c993921d1260bc26d054530562fd85fd054910965638424982710e43954c11870e0dba607c53717ee255a37dc6f90df6135a505c867141621a25c4c2d517112c3e1f78b0e80ff0ab403f8848981b) (ReplayFast.packedGroup 6 0xd740d087c700ca2ea20cac381070a226c4af86d917161f2c348845b100e231c0ca869107d215f44cd816105ee122c3b2899905321e744b58185021a06e41ae41959786172c0ca89cf0816061457f88d91b0d065616387f31a2237cc6dc416f8d22116c4ba84a106da152444d8381032903ee4aa87f107320e5c1c883e9134622b44a88c8d0ffe296c07d8c8d14b6124c3ff839907d2268c456867519ae231c335861d033205946fc8399094215343f8839707221b0445686f5048a0d944dd89750e5a1f9c3958aa30b462bfc4128b17087e01a404c88c1140e021c6b540fb92b206045a78b11158a0a0c1e283c904fe116c5bf896705e60b3c16586f5118212ec0868aff0a9a37ec4d7875301f620143ef8a9b130d03ee179845b09261ffc3f8875315321d84250830d179605bc28c80fb177937ee36c87b1054537e622d8165094237e440382fd12ea1d3c37882050d221e1a6fcc165094219d424987f1058a321c262843f0a0611f4102829f0ea6022c2248ace9bef0bf45954df586fa1e626f9c111059106e61598065034105ae0b58830832b20bc0dc81949be31da44fd899a9bdf041c4b74ded83ca0aca2b7c3e50add28e610287e105920fdc085888f147137ae48684911b6e1e3c3ce814b02ae116c2878507098a21f2687c4911a1d37a63b18a7d0f39044e0a981130d45379e06f86829a6f094c69b88c099df12844c28451094924c66698d63179a0db4637838118ee24c2233ccef08cd37964ac8af30c8d378e447886d107137861228bcc8ce319c426d4d9b8d22366a6efcb09191d020e0c380829bbb114c3a94ddb892619d40cc41d183a22fc26ecc89509fd24c66458d3b1261294e4cd8a5294df205c18c8ac914dd375e12d898a8337226c1c38381107220c40cd8112800f001c4b447d3891e1f4c3d14a6f94de0b226eac5f9174a36926e9c08b05412cae1f48b2a9ba30a944be8543106135064ab83e9030a35026e7c187092d3736138829e8c4f091405b80b90e6a2f6a230c9170c4d108e21184609b972c5c3354ca995e6161a244c4890e4510ae2158ca8993f327c1644dc9837220ba6e3c7f108722c9a66bc9550bf619d466b4dc58cea29626e1c0eb0f3d37066478dbf994a2e926dec2d9132936ee3448dba95c32b844ac4dbb83da07126b7c3e5077135864cd8bae99a331bc4424ccd99c233ca665cb8502e62e1a442c7bf0f9a328220ccd59083110ae5e089571ade10ac4424c979ac22e1263fcd5510ea355a5facb85195e2e1a4cfc2f90589113e22785ca8c1f256c3078c7e813b33444a840158026005404e490f8de612dc4cf442f921e10ba1d9c3b3085d246e487891a8ab70ecc48d44238ab6108a494cc9712512e9e64b8ccc974b325c665440d881a2e9a052c0a5174d107e5fa841e97232e445d243f187e2255a519c20b1465140e3078502981f060c6074b5596aa25726a1cd4312b132e665c895a915f22bc4ac4cb3902632ca52eca5d12b530be6178956814306040504c2198422572632c89b18c90ef61de895c97d315fc5f44db9870e226c360855c9593038c5644a3d819a033c51e4a99818a2a620ebc68903ad06360c1818c991b32344ad457b8de615ea081c329020503f62a680fc8fab1f541d74d9d8a9a2bfa6cbc3171b2e2bfa3dccd9d0f7136de16e89da9b6b05042504db3889e14226d8c2dd137921ee43d8d569b5f1fc459384391829282e439855114152d1e389896f091e315a074c0e912a91fd63fa8b4696072c0c3dc4dad8cfa19c42e24dab97ba1f42655cbc10c011a0e0708caa88271a0c2094da98dba21aa6d3c3cb077515562aa887e93cf1ce44f3873a9b4b24ac66f8b4d19e62d6c6a48d3b0e0228fa6d1cc7d1b4311f452d4d9f8d5a1ed26cecbab1605366e22a85c69b3336644ac493f8f6e1e9c49f4d99830230f21a3c34708cd25ee09c897b026d2e365c68ba48f1f276c60e405d8eca2df404584a113ba017436c827905361e7440387dd0f1e1d426a1c4b9115d2e2663b8d6c92ef25541058b89033225da5d4cbfb175235a261fc241152d270e39c878509b915be3ff82a30ade0a723ffcc8d1386296a2eac0871a8620a2215c6ad000a30fc0b844198c961e9c2ad87ff0856175420c4d978a9a20da1e3c90d0cd50c8e1c483c705ca07441914d958d761d643954d9384e2262a3bec95511fe1df4434819b039e1dfa083c115020e17226c8caad18ad362e4868d89933a04ec6c3c54d10613616366821710d5360e66c87849b031b344ee820f04121e8a6bfcadb16be25445778ac708c935f643886cd10d525fe4bf87669af70bf45954d7992ba06044e44d7781ce03840728aec9adf2f045ee88851ade2cda60ec2fd183935d622f8d4c9ae707240e3426994be09a26b8c6d3056103ee07d84dc9adf29b43564cdd99ba135a64cc6d905352c4e5898c989adb322c650440b898a02bc20542b999ce33a4159c2b30572259a6b5c0d310912cd664187cd166935a606982a2996305345b84217842e32c22b7c08b0add359e40e8c7097e72fcc20f4d6585fa02d424a4b8f971e2e926b0c567170d32866508c989abf257447f86050cc1354e0228b1c9aa321bc436869108b614240a08d4787ee25ba6a2c79f0d59350e1be8a20993b1fc464e4d4182121e8269cc2fd103a125269bc81d11052c16652892b192e)))) (q (q (ReplayFast.packedGroup 6 0x24341d18951115a112c5af838f014a002c5d58bb9120625544a88de118de0e6c38083a30f9a352464183a1072a058c67d86c1115a2e2c4dc8be50ab62484086895512a22e2c46383e9074622b412982551376257c1e088110fe21bd4659825504a6255448686c10506037c3af896500ba277439586d9086a29fc60c428388b203b4141854d12de12441ce8b6888b3094c46089cf10f21752086c36d0f96226c1c28381100e0bf417989f915de03ac3d98b8f176a2f3c3e78bf3160e323c6528929021a1f3464189511bc231bc5af838f014a002c5d58bb91206156c49081630f960bf457780eb0f662e3c5da8bcf0f9e2fcc5838c8f194a24a41b68381100e226c4aa870119f61b043f782eb058e13145e08bc917ba2fbc4988d8f10222cf40048d50821b2f045e48bdd17de24c46c7881109662cf40048a010a8605840868d5088971fc452d842106da226c1c08db9087e10e420580cd089612d44aa84930fe2231c33a8765101e316c27284e9040a139a225c959162220445de878113c9109e2a4882e8817243436081e3081510864aa8c8d07d2243436086f504a609544dd895f11da2044564895509261fc41088d810c8e2b8c39c84bb0d12315a205ccb31ba10e760b2861a850703d4076423b9182273c38b41e38de21bcc6e8406580ca25444568817065a0cbc1b483191396255c0f18955047625444568817065a0cbc1b4831912ae078c54481a084771fc46d184930a2610fc55884d5097612e421341e392aa24343608ac907d2078c544899f05f212ec57982cf0fe2323452d87ff156225646e68dfb07fa19d44078dc7164e022c4c387390eca279415287030d65078e6b383e912aa24343608ac908b6078c3ff821112b22bcc65485c109ce14c411bc6d901160a72108c7f11402255425c8675156236bc593898713ca1c0c64d41e39716273c3e583fd0d22292416389db1bd6122c5678aa68343200451a4195921a343a0b7c6d710020ac208ccbc10825043633b8923121501964ab86c112a20fa44d1806503c601944ab89a3115a25445c58a8b034225445c589a30d8222b437a825304aa26ec659895f102204340ca82dd183a25541fe88c716fa116c3488161133605042e388070aae0b2c51789cf0816108418789230cde331407a410d84a609544af881107d226ec1e08a8b0dea32cc4a88b8b13461b040b7811911da25541fe8ac919de0434400805c8233116c4a88b8b12aa2a2c37a8cb307fa231c08c878f0916043208cc3fd0dea32cc12289a3021a122c1fe8cb302c228843ce87ef02321a441f486d90f6237ec499829b100a1ccc04587650a1e266c5e18a3882331d4c3ac84a1023217320d0c7cb100e0bf422d869109ce1a7c36c8211034237a44aa8a8b0f96201c17e845b09ce1b4c5c583e913460ff40b08237159e122c6db8a21058e1fbc05689cf12be0614408800906da0f046a88c64846f231c1fe880708b6139c36986cd12ea2a9c08685cd091604620f1c7f103c608dc0f188ad04761fc41f489a312aa335c46387ff0926296c33a866b0c3a066414182f909720b3c6fd850319ca09fc10f8811078221944678c7a85070fa46fc423b991a255211bc9591b3206045888a8d06da0f04408889b18ca32d44398739046e25bc0a9848f04fe1e8c16382cf029612ec403858e846f1fc421f8db883c71fc41f489a30d8222b437a89bf13760f0465982830fe2268c36081e3091e1e8c4aa8165118e0c320f1c25304aa257c40886f519660fa44dd83c1048a268c360816f073a23b413c895519ae2b246f188c70926296c33a83eb094232746fd866b0c3a315c44a88250abe08ec0f1823710ca09744b4439d991a2552141c9591b32116c1ce8153091e144414187a312aa2dfc0a588c105fe1e144f68dbb0a1d0e76129825512be20441f489bb07821bd44d186c1073a23b413c89551592296c2508aa71bf627721cecc8d12a90c3633a8338837311645d841a18f96201c1f48a49139e13140c28999078209e414e419592a22e2c3488deb12a90176245805c82df20444038aa712ea21cc2a9845b0d22002443485c90e8224442ee8dd9107505ae36c86d70a5104360b0899b054a2f0c22580fb89421aa2032c95701f625544a88957171601942488db7183a116c3488deb021a30745c588c7073222b437a825304aa26ec4af85a304f205ac40384b9028105ae2488ae9098a273c0a08aff100220142a68b1913161dfc33b86d9094e1d4a086c7cb058e201c262814080cb25444ab8b8b07320e5c1c889a30d8222b4032845b1376168c129825512be1bd44a88b8b118e0e641f489a30d8222b408689bb0b46094c12a895f0dea25445c588c707320fa4456880702d609e460f8ae9098a1a44400856f053e1b640458abb153211244cd416b900e26ec1cb8391134605ac60e80890f1e0b94173837d0f5e34dc5958ded06b905ae403825304aa257c4dd86f517160fa44d186c1115a1a444008355196620441fe8c190536058457f808b01ea143c4268dee821b1d4427384a10db215243488bc3191a17d46f882790db60a7431d899880cb1cdc3e5880708b6139c0b786f100ca1bc4348845b0d8202b41b68a49058e226c1c0879909162b3c4cd854302d60e72032c6d917161f2c17e869108b6201c1f4836d070a065452484c5139e26642828185021a) (q (ReplayFast.packedGroup 6 0x373c4ae4a139ade2572210c42112b112d625a895a832b06544ad43a7915a0e9a195c32b030a2bfa330c95d0fd6284c33046098c12257223dc57d08f5029e0c580a700e521e63ba887890fb1fe443e45518aa22e326f9c95903022b12541c2451b79006600d801902e1007600f801d02e1195e0a08a830c82195c30e4ded810e37b441446718a2a19c25a4c4db0d122d224c7c8fd12a919364c7864d169d37c61f683df02b937be255898a9bdb09dc14f4d1f898e347a6f5cbbd1462121c2748c569bbb204447e89e4912f0c6c1e9454f912e23dc2a74ddb92aa3054692866a99ef060c1f888d5077133064aa854b177a1a145d948f391ee23ca529ccc119ed1a2e37a8d448a9f1a2c413453d8a9e14f45294ccf9ab23634667460d84a60954533460b8c1a182c62b49358ebe11ca1edc95511fa24d461b84a107b51c5616d82d302b9053e38a84a10e22053a286c739059212742864dd98bfe23f43f54dd180ea23045244dc7968202dc05c8af3101a253a29fc9510a7e2b626e0cab105911ca64eb87289b770b243978d169b5f19d426c84db087e12344b7478f92a20e1c3c74da38a9623f41064d878bfe23f44114d8192aa17fc4aa854b0ce624d25b5cb6b05312c561be8b149aa7152c47e8836841f0814107874e943328644aa421392b6084c1454d4787d20a6a6a2c89b06d9349639e88fd1911137e31084df09b20df43fc82849a23256425c8c0c9a1f2e3c2ed8b8c99ef2dc44a88b5d0bb63512678c6d90dae0a72430c8ab10c111ee303847a99cb28045f74cb399e217ca64dc37d11de19aa58dc5ff16352c7e58f895498e731cc4aa4c858a96277a625cb971072226c62546258c4a0b22639c5ff0ce61eaa042c6d90da20a6a00ac0850029312e2a6854b027130de4fa8a5105911e5e19687969797155c0ce4b9989760b12500c42511d62dec5c78caa8fc30ca419389ce8fb3226c259422b84562c3a351cd5b0f6e2f2a27ec38109c90fe64a8857507f1109e22188990b490b9e4aa8a51084d08de3478534825704ac0a5879c82d31fcc16e8112800f25443e582fd100e1a7450087d30d82001c11b87cb05fa201c4a88a010d82378c3e984c5015e02b4054873506da29a444d8831107221bc0b4868f12ae1e4427f83e90e5a25540f1844912d613f469241698a6a05a4159814108fe2e6211bca49058e1fcc3cc815305ce226c1b7836d139a0ed411b88330d1a15340b6816712f62a9c567814305ee258c39a423790e625bc4d784a108a2141c11b874e85cf1b0441888390aba25bc21a8a5512a9001e4a88c1f0f960bf417d88070d82378c00382e7058e131405680a90e6a0db41b5889b00ba20e413a886f0d461e743c8868f0c9a0ace4b789af08a21422003c7d905661f840034c1f872a30661bd836e94ab150c52a4bff99b22baa3d7cc8316121eba59ecb3d132a094c40e4b6d8ebe2db25eec0e1087e3212581cbc1160521ee43d8d5492f725ec4a84bdb8fe21ba25e7c31107360dca34fcc6f0d3d2f2e47488e508452f1e369897882e305c44a885da820b255c08287a09763273c16e82c697530a7c403874c974725645798a6717ed0f464a884ab02be30da1c4c38907a12d3e4aa88fd0c352d0e3ae88a70ea51bbe26386ee967b0bf41654b35849a255459a84c515e12cd65448a1c95771fc422184d48def257447d8aba863f1bdc18f441192ae043c20849b38d2226ca55dc8bf0cc1202e3fc899487c70c041f1880a94ff1afc6214a398bf224aa4b2c32f12c905664a38158946b273c1634a1989161ea23b3c54710e61d9a240c8ff090127ee48689fa941f0b8c505c807059d16864aa85450b42067c30f4a078cf633da4fdc899174519964ae85ff11fe19924f5c509028226ba283c50d13d6141a4b4c7f108861572331c67b0cc5150644c8541103612ca331c3eb0cc51bbe377896893972b345c749b99ac61eda4d7c86d10de351a4d1c90d1ba126765da8b4317dd0eb61c383ac8aa31ecc5c785da8a73154429c496587460daa4afc30318e524c617c82d092171d7c4b248ed92aa12fc66b847090f3207c50046658cca2864330482f97ba107a412c75f13b91ffe5838dc08f5f323c3d747df887e144c26c47af99a61eba25fc4bf1b8d0b5e16b82f305951f4e6f08ac1065a0cbc4e747cf941e308a3e3cca512511ec636c874c88c70bcc165438d88c60e323d7cc6f0f9a31dc652892916691e3e6a989508eff267458b8bc68ec30c745794751955a163a399c319144d1ace52f8a6d01f51a7e64187cd1a251a0e5d681328cd3036437646478fe210e42ae463b8fba2e722eec6830591175617e80a3059515be1f58c0c8abf2b0412280a9015a312a272c25306360db225ac7f117fd11661228bda889709144314421924619dc334440b800617a40bc439d89e610fc35443699bb62552141c4a11bb9043639e88ff1911019637a836c80bb0194086806500ba255a108c7d312dd04361d1881706320cbc19688ad12aa2434086895506d20cbc19689cf14923232086c9570422379202ec95107360e8c456895500ba04344a88b8b0dae20044fd84e708a2115c4be8a01054a0bfc50582830dea094c4dd88c11496273c43c819485070db444d83810815043636b895514b61ebc27386c1121a1fc43e9842108a20db44b7847d11360e04213405d92aa) (ReplayFast.packedGroup 6 0x25540ff82c1118e256c4b68219037a06dc2ec8289055a235c4d945658776159439e895b0fe2124c5588c81101d0a160ff82c1118e256c4b68219037a06dc1be84871556176414282ad05fe1854152857b11af25441c080f30dce31d230ac81f0da628f22ecc1ff016e23022cec0b7118116566c2862c8b13123462b4583915a0dca2bcc951132e22642a58ad88acb369c4ae431387960c4a2acc3cb07d20f0229fc0490b2a04ca22ec2f902e907fe22e895b037a2a344a88c4f03fe26cc2ff89548a5b1b4c2ac856489ef25442bc853e83ff2d845468951015e110c33d845d12b606f432788ad1a8a131432e86530b36160c2a689550a7e14b4615859d146e19746a28a8d12aa14fc4a881ff0af606f422e864f115a256c62789ff0cf6110c2c1859b0a9a249449184c518561fb44038589015e2bcc6e380010db20a94273848709ee315c54e8a310e72233446b8da88b3b116c12f85c70db2155c1878dc68a5b15ec221867b13da14b43ef84870aca0a922c4c97112ad07fe4aa865d151a02bc4a8867b1a8a27f46758589037a117432788ad12b6313c22185830b36153432984c50a7e167446688d70bb20c3c2ab8d9b03fe2a445a982a50e72120c62b45d9816e02e44b0459d8cba351454680af12a219ec221859d13fa17640de845d0c9e22b405c895b189e27fc2cd8923016e25842a684430cf6313c18785571b360be40ba8c870b62121c30a86ab12ae128c59d88228fa3110c2cd455189e6165c57b4413802a2eac3de84250aa232ac4aa87d10826342459b800502e111760578a8d12a211744aa4e0185f20b3a4c8c493132137fe456836a9bfb25543398a18993f2f0c64f419182da06420cfc197033e188a6fdc2a5159e06e26facb87170a2f4c5ea8d090c62159a393ca030e4d06460c886da822f05042848117059137462a584c29b9f255c0848c2e956b342455a46a39a9a24ec3514dc587de2bf26d0c80705951d8e3b18a7d0ea90c4e1f283128bdf0f942f7435786ae35225b9c0af01762872201c0b508052cf63428abb167a15ec21d8a9f1716255a59ec4930eea2bac5de80e8966b20341e94abb943a1a1424989e915752b764ae881116e52b5e4a88443153d2ad659b8957000606b415e43e383d60e7c1f14aa384960daa537c3590781298e0c0895694a7060c2ff8416937b0cbc122836c8127255447f84930c39019e03380930132259a113c22705520a724bcc83911360dba48ac89b115a0dca368c6d112f1241e44d86ea920b123441e488388e2368237bc95d0eea1bda41ec9550672129c48488950609015612a805490531bd434e4827913232123f4ca030e551e661c08bce8e5b0e541d089668e531d7c252468f849a267a32dc299101a31d2320c75f14c5113612686a4867b113419e45418a4621ea261c951132e166a23dc7f1120e225433e882688cb0e6c192837288bb12e450e4457966a25421dac32906d50eae22d88ab09590026454800886ef09146084341890e315a004c80500110656394872c82b71b6436b898a81f3254407c815b12f5054e0c28187049500a62128a52802b2b5c2328950800f0c64360881711f6378c19783b7065a273c0148195000e1bd446082f7178e0a942a0895106ee14dc00a892512462b7436088fb1bc60df403a8cb912aa0aac3f485430cde241200ac8fb154623c41d58829122a24441be8955055632e43378790800f00a4197832d139e23ec1db8a49146a1e641be80070e2e255a003c029065e0cb44e78a4906321b0447d8a3505d6054c16288070f320b840ca88170532001c5458879002a254455a845d023a20cc52a8954800f2a2c003411d908620f427340158d820ed2003c029065e0cb44e78a4906321b0447d8a3505d6054c17083b5102e0c6447d86c100520cbc19689cf149228d443c8299058a201c3cc82e5002a06541db895106ee14dc55a88f108ba249449181a10b820d0408e86410cb6001c54a43419aa21414419811b06820a921dac89914de157200ac32f065a273c638832f118200a419689cf11f60edc60e8883002a37d20cac195059a1cd4197832d139e0edc38b8956832b0b3439a8029065e0cb44e783190d8223ec40b837d00ea255465c8799159221f416389bd05961bd417e84c308ae065425084a480530cbc19689cf06321b0447d8325076e0ed440b877111c62a2c23d82cd0e6a37141be8dd10052255455989fb09862cf417e8dcf1acd11ee197832d139e0c641db8aeb0a8225441bb834108f5130e1db8319059a1cd44aa89fb12a20ddc014837d15161bcc36088fb076a205c22b84c30d1e2a2c197832d064a0c6440385871b9e0b2a347c4a50eb612846fc81410ed61a3c34987090fde17126fcc1570296141a6e7cd3106ce031c0648231161a04cc07f80fc9b8b1c5c4ab4add8e2e255a551c08712ad29be44c844115b928064aa890d0a92185c0e7898884bf201c12f84e6934f1a2433a81c0881b10345c280a5071e2d7c5ae89a7170d0bb64ad87f305d9184e1928a6e82d30b840b4460f8c26183a209c42d082527664ec8aa2885b10b45004ce5885a33925eec0df17b916862d089508cc7198c4ac428381be0a0a2b7c56f12b12c5637a82c491df23bc58a47d987021f625e3c813178d26ce25c89b2837315fc0dc43ad9b8a2562174c23f0759074617481d09adf))) (q (q (ReplayFast.packedGroup 6 0x2f406580cf0c0e14f22a7c817064a219206ac0d5179514be151829d100e26644ab452783ba07ac4b3446f902e2044588441188b6201445884e687ab256434886a686bb25744a98476869b149c4ac42578e72182a103cc830f9a35b201ec3d5013d00de01b803d053d06760ce895d040e0cbc1968af2840f06740de849f12ad06ae04d89550cea305424385490cd506762f0819d16ae06ac12b88ad033a17845ab82a10356095c1cd899b016a1314348845b028214241a6803506ba327c3b68201040e1a2c208881b1bf5104641a81671bf5095e12b836a86bb266c5ab869116b228dc12bcb4105fe37ea0d5c0b5033a2d5c297808b08b61a4405b80b9069a1b6403181bd0376046c4ab841108de0d741f78b4115fa1e244b5836d0ac20bec1798501012a254439881ab0619067605a834d098a067436688110d22290c12b85110e7225bc2a9868c84af1a4422d8508833b00d405a84c50d22290c05b80b9069a1b6403181bd03760fc442d88550a5e116c366808b02820b240ce85e9016a06ec0de80350a5e022c1a686cd098a1a4422d8141129a290c284885b0592095c1f8819d1086204436c8063036e0a7415682a90a9e17b444d86e70a9a2e5a2f6ccb712a917a64ad88fb0bda17bc44d8d4506de1cd40a485c70caa19742bf857d0bd117be65b89548bdb0b0c14d45e995d61d2a2f0c6d3069917662a48aec8ae3265c5d7454f91fa255212bc54712de145c004881115ce0fc40d18be30ae217b42e188f31246153c12b88368b4b1cd4526455196ae0a82030c0d900c101be6378b0700dd0d3605a84c50aa206ec0de834c861b25542ff830c8b3b016c69043518cfa248c182434d8d22290c40b852f011616741a683510339167622d814112de22ac2ce886680c3037c65d405b80c2016c0d344558e72115228dc24d08b901be69d8c830f9a323c490806e847f0e8c11f8c10852f0a5c28d89ae8b3b255c0a0850512de1e241f888648b3717bc4ae45518aa222ac22d84e68b2b15345968a1710691546126836b07321bac44d85330aa2161401a8565015e02d4262869114860b2439c845512a9161643985530b01159640886bd17d61f922a8c24d173d14ce58889568a5b25bc4d78db289c7255c040819d12aa0fc41f48dd8894719ec4aa8c150a96121c335449f88ee2572230cddd0a221152078c4510e51018e031895d12ae03c40de847682db25544ad88ed1919018e057816d08c205b407884c5016a018a230c0b5098a1a4440889170406379c164873908aa2552101c6cf1876080c1f040638d22379c1508cad1002116c07286cb09ce12c437a856080c30184031813888ab19d42c444178d7a0652160c7d112a10ade4088d7c85430e6415042b3849a1a92150c24d06d505b64ab816d0e7a2fac07881bd077505b60b682a101e200d405b80b5100214bc24f869108b60acc51b8d450ac22f0c3a0857f0afa2ada159c6f511822fa417f82a5117e148436842a181e206f420b416d806a03c4150887301c6037c48b881115ce11840b6891515c90a8607881bd08ee2572144c95d07ce0ee2142c9550bfe1b6a127ccbf0dc908666d685c5130e093c3fa40f181e225520ffc83913e220d2078c0f10bfe2574197832d15e504fe2a585a4827b2eac08c40f181e2205c01a84c5017202dc05a8b570e6a257447e89170cc2208c3298923124a07fc2888513027e0dbc456813c83ff02dc05c873512ba00d405a8b57015e13143bc83fb11fa19d440b81ff113632dc10c88711449086644d8839106e150c15286bd08aa279a0ffc36f18ae22b4246813c827f226c4f2413d90020acc23040f18dea09340b7406f994a3752012c06f004a0a6201cc1ad0fae2cda01ac03506360c745794035815e07fc16080b7004a1bd40de81bb098a06dc01a86590cba194c321890f01e2002412282531682093417f813d088608642a680f30b36255444d8915112604fc24382a501ee1b4c01c89dd07fe053a10cc8ab061e155c5ac894b12ad04f64a883810cb603cc2c183730272155c09e8b5881e300d43218659015e07fc37a81bd098a06dc1dd8c4f0e7a25544ad836916e61fc42498c5f12a227b4558866b059215342a880f0827f255462b8a9d0cd6145c26340f789460a9436986af0e162772078c6bb13b100d605781ff016e1bd40de84c5036e00d41dd8c4f0e7a25544ad867516e61fc44f68ab11182255433a8493192625443f880f318ce1dec44d88c706d2138a01ac035098a25542ff89b68073255407880f30af60bfc57584430cf6160c5e7803912aa17fc2bd82ff088619ec00485110a26145428b80f7090e132c25182a50a661b4c34c86b1098e227c0c8858481ef25542ff80410a9a03dc41f88bd118a165201ccc5709b20df42468487056e128c15280030da614b438889dc806b07fc4a8803501e6167201ac9510702160c0de81ff049a00d405782c1098a06dc01381390b3a254437a82ff18ea155c02d869117d2116c09f8aeb0b8e17842e482b70c7e17a41be8c570a2203ea01ac1ff049a02bc0de84c512aa231c33a8565015e255433a84c5036e00d45b9849312a2324c1c08682806b255405781ff05820b0c37a81bd098a06dc142828916822fa433a8c57118e256c4b6821905fe17641568039006a185415283fb14620a8427486d90561176646b89b28513) (ReplayFast.packedGroup 6 0x162e2c5836c8edb0604192831712aa124c3f8843906da13cc5a089a68cc725542498b1e8b170e1c44d86c10c8d147e3be89c2867b0cf45b38950867b254447188db0eee1dd428f8aeb0eee2b3c3ba87850679147e4ac89970cc50cf64a8843b11c628443f8876d16de365428f89550126124c27081990cd605546298c9d0b160cf23b6c9510eea1ddc50888e30fe22554342849314122984335474b9376168a3a4c8ad0c11115e511845687ff22ac5eb83ff05911c8e52489bb0acd1c2e25087e90d051bde17e8ae88ddf0e841d246e585ba3072368c87905491ac66f582a48d5b0c6422c46a392b2266c1d64297852e171231fc90d19d918e63fc82ce83c307844ae460987020dca03ac37d00ea2ff44aa460791fa20446ee82c914062b22300c2f7118117b600b800f0026257439a835c8bd330546fe45cf864a0f022e3c57d17d9167636189548217203c593820b0cea042c629459394ea2814164456784a623044e780750e2d15963f88b6c8ac7245441c453d922e361a27acc0308d5101635e84050fba0abc4ad44ed894212944558453130913a669d8d3d1121138e47d8de289bb09141ba44d9804e24c2219c807059d0cf6219833c89872034513431584a60c5214cca67062e0a62205ca4308b605044b7868d056e0d8e2a98aa885132abc26e425d8a2a1a044c8425983060eb44aa416f8dea09340b7424f8a862622123c951018a026c44c843b098508d61f88917077108861228ad48433039c5f141e1864a0a220ddc32d12bd05de0bb824683632ccc35141ad872630620d3c95b00ba1b14391417b85fa0b120bccb710bb617a2035caf517e5018e398896706e6023c4bd405b961a04cc5928c3480a707846b9404d87220e5c4b34049835a2cdc0018048804f009c0de804d12aa009c375889b049a02bc0ce8807006a13140ba804a809b127c4ab404b95621182014c0290f79009e013895d065a0cbc579404987d21d22013c04d015e067440380630a7a26fc0ba80b5098a012c31f87df004e0e8c4cd8655016e02e439a8d8d006a13d40248d6316e22b6c21288eb014a002c5638aef04d6343c5dd890315ea2f046bf8601083e10bc5af8cfb0e02352469d8cd309d21e2c4ad8cbf0c7a2e0c6378b0708261b92025c53d07461a440ce8807015e26fc0ba8363036e06f401a84f5009222b40dd84c500a6254440b88710d7a012c35e887101ca1a444ab823509da14542e585c70aae069c4aa88fd0bfe032c62586751bc619b412485670d5609640d88c3b0ddd012e025895480a71e94026c19d100e02bc29e89bf02ea0d8c0db8035102e01242628955156211846d78a03009723f433a883309b215345cd4049915a22641d189bf02ea1a442ba85b107fe159439c40278a7a205c01a819d100e00046b183a3137e0e4c1b180490d6e33ec05b80b915e61cd4029804f02ea3634013882712a9009e6378b71081a02bc56d842511d62dec6878bbb15ea02d45638aef00522f04300841f160e002c481891b037a06ec03181a70172255c01a84f50e02352469d819d100e334c0db84c516be016c01381330272330c025844700d601340bd81790816086427181b10cb2190c2098093049d086609c802700b625444ab859d0ace08945948def12b5012629e83a3009215d44568817006a06742628b8316de02dc05c895b0e6a23ec53f86b90eea278c304869113de088412e884507fe20242e78563140e164c10c40498bda254429e83630002205c01a81b7098a23ec35c87751bc6181c321892316de2bcc313804f0c121fc402481328c0f205c01a88fb0d72378c3ba89510002031406681b7098a02bc5798627009e1bdc30487f108f604cc31c80488bdb2e0c4ad40498d56012426c45bb8d7a1f9229ec53d0cea255229ec0af006a0674262853d100e09340ba87df08c2255229ec24d186513d65ab824d07320daa0c3c72712a505b64088b1a82a70b7451a406d923a247c4e08c8e80b3255402c806d15de03ac5c6853d0c0e1a446bf85ed12ae1abc0c38d0902a612e43948a4280b301b457780eb171a2d7c02c853d1afe000c00c86ad0f3e2dc40c189570d5e060459b83ad0b7a16ec36886cf0d9a097c3e5415392ae00e4357406d92ae06140c3805912a213d455186eb073e0e4c1c2895702a606140c389ad0e1601b44ab818112b22b6c0b6842507622e34358406d8a52359c036879689eb060c4ab818112b2255433a84b9075a06144d688ab08b626ec17e82c51ace05ac051800109ea139a394c8070bdd1c9e18480890452351a385c3030bdd13d64cd84f506811b9e212879e8bdb003c00b85ec8da30dac367c25304aa17b2358c9f90d5d1a0e2508d17150d18565838921191e17e458240cb8d7a21c40ff40598d06004400680590d621a0c00880590c2a1a0c02c80cb0d9e255400688c1058a201c163869100220ff46b38d7f14922b3c22d895b0252122c4ed46cf8d06003402c88c1058a201c0088d67133e2bbc15880eb0d9a2e344858955166e1aba358c53d171a03ac57788c1103a31c2357c957178206045d58be5133910ae2158bee8d332db43af843f0e4d1a0e19685ec8cfb1c4c6d74615815a20746bf460794c625622f7c8c10f9517b64a989568bd32dec5c7424184820b8451a45e197e6298c5f2453d99562fbc4ab818117c9032e5318958817b)) (q (ReplayFast.packedGroup 6 0x210e6ef88428073301401c886293c731dc4ed481f9a6a207a120cd351b3d084e5758a5a817f30cc025404592b60b6402280bf18c602a4061804f048204d40af821293b71fd42cf49d9913236046ee49c3946a0c741b649c1863226cc4cf49bf957a25cc038817d118126de4608d44936726ec2ac49af97822f244ab882f083e00e44d4cbab1a59261648a898485830b044a84945848a0b644a242c18a960b024cfc319151926762a584269323363c4ab8af518422fcc0374987902e2f324b6c549172d1766246848712de25f42ec8b9692cb22cc6b187a689c3066427081550e15254e06f80e31297039c303493197ce009c5f247698de21da2494c6911615247e04b82ce920b082c53582c891632dc42df87ad1161238e2df88588e8f1d1c19e88f090b32dc45778adb158e1eb442c48c995b62b1c135487b864a3472427c7cd1a2514ae42789588a47148c319852b10f5210e6df8ad11085207e5e488628363337c4968cf3169a2d6c0d840138026003c26144818902256a07cc951070203e20bbcb85170e332c0bb81708f3f19d41a0470987460daa34bc24d12c918be40988328b0b0e0456943f992a219cc1fc456392aa17fc33142b192b217fc1d6402d86fa00b44d384f283e3111401c87b883171d242b14189831225644aa879f0bfe236c6884189800216140f8818903162bcc4608587123d07c6455881f0da61e7c46d833d119207c40fb88d311c61a5c4ad89dd05621c744038a2f12aa2b243ac84a10e722414246886f0c5e0ce45a7870903fe269c2a6889b125116161f28584925312ec5a4491f88b622ac36984e6923b26ec6b3490f92b217fc47345858da622ac2c2881f0f3e1bc420888db11a6238c4ee8865094221bc482c95515362412484c2d912852406563865691e718743358a1b18ad1da635b876891db2b3c553476d88b61db458548eb89721cea42dc7f119710d4e1a9895890b32bbc42c88b089bb0e1c26e47d599a61f52350c7c70a8a20d2184c0a9149105e6212817916bd08b611683ef0612301a2dfcb7110b5167e6df88430a8b2704645448992aa256c24988ff087e10e44bb43df887209920d7c08107be06bc0d1445d92b61ddc24440bb81761bac18d831d15e6093457840bb918a09341bf8381138e226c4a888eb017202ec05780b708ba23b45c0896114ce25545508ab1091a254434284430d422ddc2a68545061e2bfc16485570b7e167c2c048ed91d60e044a8895b16e62552475c24d05f20b1246fc1ed0d2206fa46bc3e9053d23164ae83e91af122f60c08b3a916334d455f86108583254444c82c0915f230434e472591822a32287c50f0e4a374a212c425171e2e444d486e690c72eac431489f8d22116c30748939a5a36aa431c7bd178234b2429c6791b950e2e4a8838b0efd214639e88fd0e890f5e439896f08fa12441eb484f897230222d0c5a113ea0b244b78d0c8f371af4621458b95de2b1c3d64225971e2b34075401b85f2006c1128dee8a770b743fc8aa08a0334b4566865680bf1e3c02f8b208877226429d43d792b624343cd43538cf61a9a1a5c57f1b3502464a8889901210bc63da8af4854725642bf88ae805f00bc40b836b1022255c40b825504a625744a9849e813f1a1456b40918876162a017c811102e284c1cc81a110222574429839b10c625641a5835506a621444278817077e22441518091053600bc22d869112ae14040c289bb12a20db42f782cf07020e1460b808d05da027c1eb82f09123116c12f4863902225740c08956869709141cd881110a6213c40b895d1426218c1a5895890c7218c697434b8302255a14acd45069630ca148cb190655099657c895a84c320ac416855c82db2494148826504c20a542e1816c81d703ac5c78b911352370a42dc40b16f62e440bc8b5f1b851f3e3e7895a90ab184469a8b5f0bb51f3e360890d0f9e3232035c90100d50ece3d987b512062bd41d9406380c62542135c40b04d5210e6538ba4907f329c5d34835994e24a2402cca5174d01b6584806c8feb2c2464847e9960e01b23f2cb071921107e5ef841e8f7b2f7c5f7440d881a2eea005c40d001502960528bb88f6b02945dd47b3814a002a00ac0150f69195e00a87bc8c2300545db4425884a1eca216c42511d503ae07587b2827b10b409e460f94fa195a2fdc6110c1d171e2fd85c68faf0fa40b544a38136128a08cc42d023118fe31f895a84b3060412c41ab819a06aa23bc47712b914fe2a6853e8fa3242459847a59b0e2572141c0d90505035e0f6808b01ae143a05ec81b0179097e456825e8f3f1bc45e341b98de606e210cc0df04311db60a08c9e8bef15d4540813e8b1725443398dd080d7240c035451f839619221d9cbf3076501ae03583b2881703ac47540399a1200642fb80388757346c1c6433d867a0eac575857f121d0eae66b833c86b315f434883aa867b256420582ff11c60cf412a825316820d640e0868919b10cf6205833d11be238c4aa858b0a3e0db22c5c5430fb1147e17f8959065a2bcc4aa83b7134e3362205c95715d60cf446988df11c628443bb877517162564205851f07021db228fc785064a2e2c56787f108721b045948459182612844aa84931565102e5c588ab08161bd41268d850fe210e44aa84930a3d102e3c288ab12b236642c5832d065e32a457985c10815) (ReplayFast.packedGroup 6 0x5043468c3906c5057605f815d006d02fe01b85ff1a21012622d803719f62b6c5f28c6f017e34ec40888fd09720cec4a58b93037624946b180490942068c0b5844311321e6c6a98a2500961ce4436886f08e617c4565416b92b618f465f8c830e02255c6a4842d19a625445af8163084a0bc41d9861517e624846c68c270bf20fa44678dbf1256337c5a68cf312722d6c5998d4d1ab61edc325842311661e9c6ac8d4b1a7a17cc1d7820718ee016440f8c2902d61e842ab8860837700dc2ff8d1083470cec4a584a1097219d424987f1164e3374025870311561aa205fc037017e1b8206ecd6312b633ec4e089271b1a081c27a40bf9782255c637845b006e17fc67d8adb085a19d45f28cd312a22d7c0b18381084a0bc41d98bf30fd2358c49384e519061f340048c270f8e068c491815d12b632fc31e89c11b7e24ac6c68cdf19e62d6c234846b0be60ebc6508c8b18ee207c61482fd017e296445586f50b562eac5da8bc9180a2f5407d84a701b9068e2ff8d1082bb248c00484b90bfe19d424988ff0fe219c462b8a591156145c2dc86df11e504161f686ee81bb10fc2898472817f0b14616836c80930e8c126851b017d00f612681ba806f00dc4ae859b0d9e1a7201bcadb006e2bbc46489cb158e12e44ae8d8f19f610b45f28cd31a92255c5e082f107662fcc01e8245009234ec3808d63020a00f412284b9143a25444c380dc820b256c65f8b830c7a0b640d882cf1756201c5da8bc9180a1ef45ea86570a022d745af883f06ee261c2a58cb111320fd42ba8691148609640a4862c81bb124c25c867506761fc43ef84d70e4201e204aca0f028101e64868cb512de25fa024cbe5006e00f4618895c807b2b6c2168aef1192272c1788bf312ba255c1f483b3178212e46c78cfb19a631bc3f48079007a28744ad8cbf0c7a17e45d58bb51792012431e895d07d233ec1268a608093358c5308a6b07460be44f18a630092301201ec95700f21c0433a8d3b15b62bbc46489cb085a0ecc1788bf318de1fa419d8d49158e12e46c78cfb12a22d7c0b18c290c22207c01e8d8f19f609346b187ae807b358c3d7803d0746146c384890d18661f7c40b89e480f30cec25c895d0cea0c646268d0b118e32244dd895b0e7a115c2498a1d0fe20da44a884a107021d24032839c807b363c4ad8cbf1212115201bc95d05fa00dc2cd89571a8208ac48e403785fa257401b8183118e30bc6e78957065a0c644d089bd01120fa4595881d034634c43a282cb012a08c41368097007900de17e895d0cea00dc24a84b91506091405980b112b6265439a84930ff2337426d89571656043462987dd0d7e309201bc4b9006e19d42ba86a70b6a267201bcc6f02ba352417e895d1b1e33ec56d842d0f6619d45f28b5f084a1ed4481855b12ae3504178808903e60fa42948079137a2fcc3a186d91a761fa43808d630f5e01646178105006e11dc4a48557057a205c196800300a2359c40e88ab0372176406e85190dea13e4502871109b5057633a84b904a101e617e895d189a01e44dd8b9880f325741f482fd03e61bbc044895106320f0c1c08d0b189a0efc4ad89bb0e7a247c2498c93132a372c03c815c937b0934393895e907f2b6c3738b5d107e162a2ccc1550b3120fe1c3883e92132eac508483f848a26f46f0832d121111564f185f914d50cee25c80e308a90cc6669883e81030cec19883be806f020401b89c491730fc4597483f9172151466f480599a624bc4958cdf0c7a1ec665e89e28a8b20142a2883e87a31fc41e88cdc89f727ec4ad44f987d213e427d87b10a5106a615c81a9164506c60368aa30bf206c2318ccc513d503ee5e98bd5043218c407d4aab894231041644aa985fa2de2440cc830f9a2202551cc831bbe29f2156c081055a260a54eccf117510a362528753100e326206dc0db05192a6e63c8c8b16252a463e6888084332f5410c8bd2950f2ba405485ee8a7b2574408853c8ae3204444c8c731b02047c4b7857094fb1f346df433f867e2f3a53ac39b06221822535cd3b19a618f46d249cb93961092531c36b1866193c40b80ca94c3358c6c7864500dd1efe6378cd10f7e20fa3eac7d50be528fe3da8af50bc128f6222869e94632d6c6c78a3e93e3278c527481587360c9426e418b959225bc25089e503161a2c35446958ce622642a5820c8acb0f741e0446591361192106cb97041a30da1e8c5650d6a0faa199c96f0437205412740438702256c10d83d306660cdc57d8695008600ac1e8803f101914864ae88110a4115c641d86bd0d6e27c42b8471b8d7a20ea26fc54b1132110c4ad821b07a60ccc57d84df06fa1c4c550871b1075289644c84608a43148429e4a23848a36f250bc2f9142709341624a119b3e218a504c9ed18662792305c60b172d281e2bc8813140d1a5e6b187091bc201ba0ddc7090d2e06ea4a5c0df129508965bd8224940f25442bc854b066928160658c5b091a279222ac0e508a927fe06f80e313c927f62ff895c903f2f0440f49af95de03ac5638c2908160bc44f3816312a22d7430889ae8c2b0bc41d98bf30c2927c60c889f5059127be3d4805893cf34d44d4488399ae0da444147718e422c9a384c24d0e111d5e650883e860b19d449188f906091c46388887d0ead12064ad87710901268e36089a293532f045e489a9083d))))) (q (q (q (ReplayFast.packedGroup 6 0x286415240ad8a96204447e89fb167a10ec056815e83772a2c01b415f908e1e9207cc0db0a9619cc021881111fa01142ff8799104e2e5c35b884d07e605841ea40db8972036c4ad81bb006e010c4a8804505ba175407c881111fa255c1f785ff05220ca4193834f0fc22a1c0a98da1172a242c1b388c1010e0a740af82af12f60a1c2a68607172e30dc31a864c8523010c0dd80f901b6256c022839b006e2a2c16e85d51246249440888fd12ae0fbc1b9869b11361bd465b80cb0d22116c45587390a16022c14684a70942123418641bb8972010c2ff8c0c81b7010c33a80db07fa21e40b040db806e010c4ab804507361b0407c881111fa1a441fe85350afe2bac06d800706521e94423887912f218044cd40db92a20e6c1fe857f15d620442ff837311361f640ff8879108e266c52a87a505ee036a07cc95114ea0112056c31505ba0c444d98313030a28d2022c043006e03e40228ac105c2091405680a9166a06ec4ad8b83059e201c22d828f9022209c38786fd094906ee01b80f9008a2b0405680a9166a27ea022c03701f225441c381bb1bc2011456041bb80860a3c40888fd0d822b240dd428f81f200dc4a883870abd0a2e179872c81f312e402180f90ce617fc1ea42878d9a1d641f0422b9ae2058210ac95b05ba0c641e58b3b136606141678bb1129e0854147828683e719cc24987f117ba28ca0d8c6cd04bd03e601b81f312b60b7454583fd01f2131411540f9836200dc0f9895b151601ec5778b5f19a62f940218d630e0203e4075838f0f6a31bc3d989030ab6116c3488d491a7633ec31e8cbf19061f3449085f912562d3449c8811124624942ff8bc105e218545f98d8d00a2233c66f8cf316b62ccc6a68d5b0f6e192c21188b30f4e35646a58d3d0be60ebc1038c7717562ed45e48c0517a62f5431486310d1a16e41d6422b82c236845ca8d7083e7010c07c88110d8223f456481bb915621e440885ff0cea124c3f886a3075a2f743c085b915d903e667d8b5f071e1ecc4a88c6f12ae00dc5f28cd301f20e0449384fd19061f345d580a51206156c49081f3008621e4145804310f21b0447e822b006e010c4a884fd07020b7403d89c30dea06ea0f9c95b197e18f416e807b0bf224ac4e18aef0dea03ac5da8af517e6014466f8cf316b611a406e8c77115607cc07d8c0517822f22145c3fd02c108ae2ff87f108ba1a8a0f9c00312160a0c0e8c6d91bdd06ee4a8838111fa17fc33a84930fe22eb404984e118c6133c6d089288363010c2ff8d108103266c3c9405198de320c3e687fe808701444ae803712ae02044fd854b1132256c2f682dd150e1c8c05680a905861cd44638d251742326c3628043051502064ae895707d20c640b5808106d906a63e58a69154d068e63b820680a3257402889570bda35bc457416b92ba26ec626407b81461bda028c95100a200dc3e9895c80a325744a8805100f6256c31e8cbf16be0e3c3d98d8f006e2f946698c6f12ae2eac05289030ab633ec37285ed15de1c8c07580ad01522bd439a8bf30d2d052e1c281d080f725744a8807b0fa600da03dc051121a1c0469d8d4916be0e3c3d989511b1e257401b8be518de1b0467d8a8b19061f344ab83e90bda116c03d86f50f96358c60f82fd05f62bbc07587b502d6240c40b832d0ab62b2451a8bb112420b9465e81a319a6185467381a90526271203dc5ed12ba0fa45458cfb0d8224340d885ed12ba2a2c4dd82531182159c23b89cf010e01ec40b83670e2e1fc41be86c1121a2b2431f81bb094222340ab814b1bee235c403850683771b043f384a5100e368446b80c900b506c63e5880705fa12940d88817065a2b2451a8bb109420bac2488df90c7d06c65af8aef01d61c0469d8d6302d5068e5af838f1b1e257402c8a3f0f5d05ae3e68c8318de2d7c1c787b30f6a240c2ad89211b1e25741dc805915ea2fcc3d7415d821e22b46774159911a021c46b410f8d8224346198a6314ae1892028c95d12ae254462689bb133d010e1478b6a806f00dc021895b11fe1fc402886c108b9014601b804312b623fc24985ff097e099406786a2808700dc3708051090e0bdc4a884b900860e6c01b85ff0cea1e7c289837714ea23f408784b907361bd412a8b7506e623cc44d86bd0eb20652087cc3308c1036e14888ae80a3010c4a8839b006e17fc19d88fd14ea0ddc0b580370bfe1a8c67d804312a200dc53a8d3b0c7a334c12687cd17ca2b6c5af8425085a0ecc1788bf307360ddc63787e91906309c3e3892b169a1bd46b188fd0676255c0b184b90bfe19d440c815d1b1a29642de81a3049a1bd422d8049021e0fbc1cd82fd00fe07cc36988210506056416480510616036a0d1cc29103e31dc103833116b62ccc27485f303460eba0b5c81118661a8c35b8ab90de212840ca415d8d6e119455c8c5f032902fe2a588fd0cea226412384f7156d01263ac86c70ea5010e01b80490972010c0b58049017e057401b80430972248c492867507a6205c47e84de82d7152c47e8811144a1c7c558404395b610b43d98049048a02fc0ae895b1b7a2bbc46489cb0f6a240c56382d9059e201c01b8b83097218f465f8d63124624946a48cfb17ca334c4a88b5f02c62044614861118c22fcc217816b009205744ad8951008611b20b5cd3b0e02207c0d88d8d119e1a446a8880708b6) (q (ReplayFast.packedGroup 6 0x2b418d89c7015e25444ab8c6d007609540188b1d02860dba002c005004a02ac25c895b092619d425f87f118ae216c31f8cdd15d6055c1994005804a256c55d80ab004a256c4a88bad097202b44e384930cea23fc2ff8817006e12fc3f88c930ef62c9c42981b50912158c04988f315d600145ce8167128e087c62a868d12ae0fc4699404b8e9e083c67e4025815617fc0568817006e009403788fd08b6012c55e8a2f0dea242c34a404b823e152c47e84b9144a209c19d8899172e0c14221804b12961284436886f0df201f4252406f815a00dc18d831d00de255c03888c1176101be056831d138e00dc01a80250ce602ac2ff881708b6255c05d857b009e14ec3fc837d090e16c45bf88c1058a273440384e70d9a1b4c39c82a5132e14e2027c4b9001217fc1638aa91b42013c460894d0eb61d743ac8b7f098e0df4479404f858e36840764025806e04e401b80ab01ba23f44a88957137e079c25c80ad102e0cec06681b7037a0674403810502b62d7c1c787b3006e25444ab89bf15b610943da890318de2b1c06680b515de1844630891b016e06dc08f80dd19f603c46c684b90c7a02b46698367004a358c027877b197e26bc037415b886630ac558804b0c0e25bc50180051896251c0d78714827311b412281d4819b02ac06e803712a2255c4df833b08b612e409c803712a2255c4df811f067602ac06e894b094223f422d84b9015a205c37a84a510fa2ac40664139858a15a4558804b0c0e06c4619411f804e285a06ec03712a2255c4df845b0cea12e405585ff015a00d44e3831b063a02ec00480dd0ca6047c4a881e70dea09544608a67010e2dfc0e3837d039a315c28a85170272315c28b85150eba1d6426388f2827312944038da110fa0b4c137802d02b60a7c22387531be2228c263877e823f0b1416389cd0c9e201c17982fb05b6139c4cc86d909521cb438a81c9066e04e206ecb5f006e25444ab89bf15b6109401a8bab176a02b405584b908b611b45e08bc9067602ec56387cd19060e3c3d987b5120631bc57a891b1242271c67d863d0bfe334c06e803712ae00d405680ab08da19d4004831d0bfe1bd44608b7f06fa2ecc41e811e81bb0b144e68569100e0bf42738ab115de26bc61486cd0a02309c1648b370f8e36ac4958c77040e0cc45ad846901ba03e647f836881e3254405580ad006e0cbc19683b715e603c4465895681e302ac01b80ad065e0cb4579815f0632116c1db89510972255c0f380090676071c4a581cd0392128407888071b42161c46080870e2e09bc46b40f1894a1bd427780f900960c8444a888f0e06036a055c0ad006e25741978319065a255c0c080f10156232c4a8872309f503c64ae895707d200dc0c080ad0632116c40b824702be1d1442884b9031600dc0c080ad06320fa4428854b102e03c419a84a3140d091e4ae895707d200dc0c080ad0632116c40b89510972057c3a2885101e2062e4ad84930cea0cec3f886c11402315c3ef8b270c7e378c250873913ca1c0c10287db0ea622544548aac81e300dc0f38181015a0cbc1968af3038e072404c831907d221440af845b102e0f1419d80f107d2201c2c38ded118103c607c86f5094a03c405f40f9858a0bec1798c1f12cd03b637a84a4819b25bc5cb80bf0a921aa445540bf92de25b425040ad81f2062c2ff80ad16c6256a056c0ad048a00dc16c8433033a11b2056c0ed01f2062c47e80ad017e033425140ed806e03b412389bf12ad091e07c818b12b62cf464640ed81f222640c588fd0bfe152c33980ad10222e8435b82470e12062c0768956848f13dc05f83eb090e1e7c2cc862283ab0b640d4c4330339062e01b8b1112ad059644d837281f3254422c8247102223f44a880ad006e255c38480ed015e25cc4df817f02fa256c46086c110f20b1c3fc80f90d161bcc0f184b314aa1ddc65c40f9858e1fe405688fd1022256c3608ac9035212443b58165061903b640888fd097202b419d894b01da1a2c065804b0e721be43cf81e281db02b419d894b08b619d4004881111fa17fc01b84b901f2062c40387fd0fee05d412a825314ce21f45a080ed163215342658b970db621c41ed81d50b89062e34c86831406062a148c6f5058905ee129817a848f00dc588895682bf009c34740f981e20cec230894b1309036e5568288815b0a444ad890d02be00dc01a80db0cba19643218957015a204407c89510a96226452285a081b7255c148895b121a02b42ff88110e8e036c01b895702be00d407c40db92a219cc2a5843b048e21141f980da85230a4401b895702be197432189bf05810a4601b8957117a257447e85ff02be00d456e8ae9137e29244a8857b0dea19cc2a5890b0ae1057e25c815f006e19d401a8569151a254444c844307a6135c2ae84870d6e15e20ddc95b191a12fc66b8aea82bf255c01b88c511fa17fc33a803515ae0914129825514ce1bd44628c5111821c5c1be81991766317c08fc82b105a065207cc8cb0c1a2a3206dc8ff10f22f6415240ad918a00da022c6cd09cd010e47f8b670926099201bc0db0a9619cc021881111fa01142ff80f9048e057c01b804312ae011406d80ad05ba23bc0dd86730a9603e4123881111fa0cfc4138b970d6e211c425884d10820fcc152811f105220944ec411f8f4a047c639415f92b621e421d884d07e6) (ReplayFast.packedGroup 6 0x57c604425792ae09344ad8955013e0f7412b895907c62b140d6838f05a60bd416880b701721cd423b438f92ce1cc42dc42bf87c609341d885c70a82259c39882bf0b69095e4ad895707ba255404f824d04ae0f8c01381ad07d213641c785d284af2554348833b12b612e42b58957092e1c0469d8d491ac6093465f8c6f15b610b45f28d431a220a8c2ba85fd182a2d7c21282f107662fcc3f485f90bb21adc000897d0daa095c197895f1bce25bc2a781ff07e224644898895111e2144556860a84af0dac692890719ee157c624825710611766669801b000a18f41f48b71055a1b9c0b8881f13c633ec19945d385a616f22e3c3b1058e0b6c2de43dd878a0f743a245bd8a4e35cc4b34541849a0ec42a085bc8b8b2ef415587848b7b0f8c12685650e62287c4b385b985b616d60e68bf08acb0f142b245b18a360fa4558885113c9168625d84b91509167e6ee8b39115a30ca04fc09f12a1166625d8ab0882f1cbc20b8dba8b1718f466645798c7a24b20cbc1971b9114ee3808d49188e356c4968b01169a0a3429d454792b60cf404844278ba6151c2ba84268ae32b1c5778adb176a03ac471453b927e34f429d455f915a31f22a0c32d065e2bcc280453b9a921c0453d45398ff61f042e288648a4b1f942cf45238a26114228ccb8115e6285a228c4511269143637a82c48a0f28f43ea4501849a0b1202bc23d00ae02e454b44fb85b20b3a27cca29059113de66d87cd1a450cd64ad8cbf0c7a0cd21d7ccdb075d13d61818a1289df02940f9448f8fe2123c2888b4889d302d418182c489c30c0c40e82c489672b6c259445796e22b6c5af86e708ad137e4958cbd13e20af2267cadb0b15119653b846486c735241b144c798de320c3e6830d1aaa21d46ab44579a5a2afc22b44b395de2b1c01444ad9b7e0cca23dc92308f512a654d8cc6894b0b24286849d09762d4429844a3844212463f8843f0d3236e437a8ad2891322ac25686d088d722ac5494465856a05c2230c55318010fd669e826f07ea07a42118adf0375117e360889912d1115e56d890088ab34ec15e443b9a5a2afc32b42939a7e09bc380828d05251066398804d06e50fde6418a9087eb1c0413543f38a22315a1f6c24508010f865808cb314ee228445a433f8c7a0cfa0bcc42d02f10a465ad8469051a35d40f48d5b0522108a1edc40d15e90f5e6ad8d3d1a9609ac66743d3997a0142049c80101250f2e6418c6f184e02ac1df43c392b205f45fb43bf98ee201419882bc8773201c57443af988e356c3db892d16022d3469e828d1a9610621cac01518090e3e1e4874486eb0fdc1644363988e1c04190434f872a0dd2186cddf18ee20146458b4d194224e4198830c864324e4190429f9ac60a7a19fc92d199a0af2075c0eb159a02fa19ac92b1b7e2d34527893916b62b0a199c92b149e2d345184321836e356c19084228477094c4dd823a864f24f4149430d836e2d6c186842286431edc0d8430d967e06c2185c1bb08450c1669e824685cb320c3e689208583293c15ecb4d16b60a7e49c8c47052707a46ad842305231edc0dd428d88be24ea137c45f1a9d09ae599893a848f2ccc6a7423799c233d210dccdf125d081e66f8cf483e71ecc481400b8016240a0f4cd8d128107566c688e88377363447241b79b1e25020d8cd8f11c906be532828c8347260c54e402d902e21ea015c02b0059062e1eb895a82bb19cc2fb408181022562006c00d187d056e0c189ee82af275c2444145864a1d2a021c04312b101f603e8958820b1a144ce409190b6256a00fc09b0121006e00f801a81e307a44ac40ed8d22171a00ac0cd002903764218aa2819b109430840bf84d62e3a056c96f0e360b22055cc6f0345024e3208a4a80fb19bc11b406f8ebe02fa02ac055049a2a2202ac0050341013e45f8c6880872494349866680772004273403787f61a8a018c6f5132900962a085250a45001601b80ad000a00940188311064a25741938329102e209c360895b176223040388956806302b40028311004a19cc192895d102e209c44c833b08861af42fb4025815a0014193839b102e00dc4a88025039600c44ad86c112ae31b401d825512c630cc0a28d8a806300dc0128951137e255a012c043006e02b400284b9004a194c4ab845b07de2d5c19d811f0cea0c944ae831106520d3c0184043815a001419281bb12b900c6027852f0ff20abc55882870c0d00960568005062200dc5ab832909720c944ae85ff11fa205c3f5895708b60cec08f86750bfe23f442b885d009e252c27387f918be201c55882910d51001602180ab004a256c01b8005015a205c5b7803113f623fc36089510972255c4b9817d15160024057817f11820b1c1758ac908b617bc40380550eee01bc33786770c6e18c40a0821b159e0572037c0ab004a256c01b800516de02b401888ff102e1b04564804313f625444ab897302fa05fc4608a8b015e0b1c17585ef100e01543bb845b00de194c30783fd115623b2037c0ab004a256c01b800516de02b401888ff102e1b0456489fb12a212e44ab897302fa05fc4608a8b015e0b1c17585ef100e01543bb88790bfe316202ac95b19722974245815d07fa2b3a021c037000a00944ad803113f62544057817b00aa31b44ab403181560094018857b12b623fc2ff80430eee07ca018c037000a))) (q (q (ReplayFast.packedGroup 6 0x1a441d78bed010a1cf4192895505ee121c47983cd0d7a15340ca8aff136d02164cd86b7032a24544ba89dd0092349c042427b83120ff46fd86750972121c62b881105a223f445585ff06761ce400489570a26145428b86bd056e27046ee8de311a6225468f40d3886632a413d87368077255404f8957029e25541f4803b12a61c74168403b92ae043c6cc81a107d2116c4ac814f12aa062456283eb0e3a11bc25286f3177a034c08784a519f6358c37a803b12ae36640d0895907d20fac38e87011a76116c4558d4917ce1f346418c6f15b610b4197832d1bca2bcc6548bab16e205e442c81bf0382237c16384e70a6202942678af500d607ac0e686d901162fcc490829d184e0aa413881770f8e32fc508834681a70f042b2868b00ca0f24065837b0e7212c425d80d30dea23f421f84511562178c2f387f90fee1fb437c85c30866078c47881250b1d034e164848d18ae1a240e281eb0a4e035c06982f311ad12c64ac81bf162a0bcc293434780a202ac6638346894b00ec4aa810f029e255c6cc81a112b20fa41f5871d0e0211bc69d8189158e2bbc6a48be70f9a320c6378adb085a358c5d580a509de15c42ad8c6112422fcc61387c709360364072848d0a222cdc240868915c22f042dc8c77015633ec2a28093068d126e22d88ab09da2aac25084630ffa10fc34c851308a206bc25d87f70bc6179c0458cc50b86142c2d6868c8903315c25b85c488c722ac2768aab10fa1a621f5c14f05a2255201dc955013e255c01d83e7029e2554168871d12a5024e56d8cc7199232fc34f845f088a2d7c32b403b821e255c6cc845b12b2053c4aa83eb07f6200404986f50de62b3c192836b151a1a2c562856107220e5c01d82d1117e1b2c1de838f18d2129416986f90b320b1a1f5c95707ce053c4aa84630dea0c942e783eb05a1118e08789571b32116c1f38959029e255419285cf158a0b441de83c908e2123428884630976315c34481c503da07ac06b8141100e235c153841888c7255c1928955029e0b441f385cf07920ef4231409388b620042408769012612c4070843f0a2611442d485b30b5e21fc3c3448181b20394252447192b20f9c38e85cf07920ef439e8ac5064a116c250846308e212ec2508959064a116c4568561122a0dcc5a082c30d060654195810313ae1af40968a470e72071400180d70956235a238c75312ea1b644c58c17054e0b3c0268b4102ca0cac2a6846f109620da231c959158a06fc0f583dc87d70dac56283bd079201341698c9487bb1064169846287b31fe455443d192b61fc424043bd878a0f642e7414d92b2182427e8a8d029a052412a81bf016e196a1d7c75909421ce42c443478b162d6c669863d075d0cd621f852285a3256c249854684ff1cf41b4414f829e043c0d041e1897236420a7c14f189a255a0a7cadb085a25540f0800502f21ed40f9810f03722dc466987cd190631bc69d859b1a9222ac3808d6304fe32fc57a814f12361bd43788921097233ec60a85f919f20cd467f8c27099e279c19d869117da255c5c38bf508de169c6bb414f92aa07840878adb000a05e421687b504fe2bd465f859b1ac61c046a48d3b03e6334c3e68c8318de0d1c13f810f03c22554002859b1ac61c046a48d3b077a02d417e814f0ff20b2a0a7c69108b6255445586750d32053c1688549178617d439e86550db50ef600288ab06761acc65f8adb085a05e43da81f316e2334c3e68c8318de133c42c8c61123624842fc89e7184e33ec19a434797ca156c49085f917e6309c67d833484ff25540f083fd037219d424987f104fe1bc45678c1507d61ba42b78cdd0e060cec1a3807884ff25540f0810f077a255433a849307fa0f4436087f1115609fc0a743bd8cea124c1fe83d1121a1b043f888ab037212e40a78cf910262b221a3c8170a650b461de8956829f19d425c833b0d52053c341427f921a2b24237895683c3078418c824f90ee255a0f0cbe7021e1f346418c6f15b610b41278cbf1ac62eac05281ef12ae13bc630855b17e6248461385f9034207843808d491a761f346698cfb0669095e669863d068d07be56d8bb50ae207bc0bc424f821e358c4ab81a104231f346418be718de2b6c216845f16be10943da81f30ab624846cc8ac715de03346308bf3184e1f1c4ac89550fe2124c69d8b110b3617b41968d491bca2bcc3808b71134e13cc21f8bc1082633ec186410f92aa043c1ee82d083ef059c2e8410f821e255c1f489c8821f095c3608955121a171c1ee84bf0cea255c3f88493021e12e466e81f712aa095c24987f107ba19d425c8cdd0fa212fc3b9876f08e2126c60a824f0cce1a4c5a341f796d2084423e8549159218bc40b8dda821f093412b89550b8e0f744ab83e905f211dc3a284b90bb21b044868817159212fc67c87f1101e124c0fb82cf04fe0cec39c863f021e1f746eb45d9991a09fc16745c782be0f764aa83dd04ae171c4a843dd84ae17644ab895505f20cf43f88493197225645628540857f0f7456281ad057d17664ac8957093e1a3c2f685d3865a2bca2e3ca1d09761a3a2dccadb02f22f045f386890d0a264c5af8859185216d65e4842a8ad7336c29d44d9969a331c1b1858b16b50f8e1268df70e4e17b41de826d1285095e4ab895512b6095c16882f592aa027c4ac8ac505f21502168c6750972) (ReplayFast.packedGroup 6 0x20141df82bd19a2073c18380e5091a2cdc550844516be15b400c801d02e2330c00d8156839f2f04164879b16be043c5d5843a82af1ec452740bf95622b8c1d186891411025e37a8462809b34ec6a487010795011617c824d058900ee5f38c6f085a02fc3da81f30ab603346308bf30fd233ec5e0881f18ee1fd435083bf19a211145d5843a805301140148955009a00ec0ab88c7012e230c4ab8b3b06d2256a04bcc4f012e256a0abc3190089025e13f83ba808b2554014804512aa00a42a4803b102e21cc5cb894907d2255a022c953093e255a014c04d0076025c4aa8029008a19d44ab84b91676256c1e88493029f1fc466e4097805231344ab4045863219d400288c7008a230c46d89570ab2256c25a815709261fc425f866317b61ad426a84d712ee266c152865103ed01166268956805300a402281a0812703640728c5c808b013401d80451246233c46c892512aa00a43e78957049a12e415983b10406023427a8303132a02c40598c2b05b61cd433e85651bfe0dac434839f0726259c0f283e901122f2a046c33b0d221772022c0290342255c24f824d008a0cbc196895e80ef0cec6e04045809a2554014803b0972255c19d849708ee146c40b8ab10b620b24124888f040624643e487c312261d42018c3a314c500a64aa804d0cea00ec049803107fa22ac01488cf0972062415b8dfb090e1ce462b402992aa013400280311a92024c01d895707d2252466984770bda1d141968045005214a46fb82fd103a01dc117823105de023413682771a6e250a046c2cb012e02341764029902e22ac38087cd19062b6c21681790f6a07cc69d8c6f15de238c5638c6119f6246c49080290cea0ebc19d84930fe22c9c66e839d0e062792014c95b197e18f42fc8bab178200a45e4841f00a2358c199404589720132018c04d12aa024c0dc803b12ae19d424b88db0972011424b82d1064a168c529809f07d219d42948df705fa1b641368277059e00c469b8a9905fe0cac6fd848716310116348845b07fa22ac0c486b1008a23aa049c955009a255c01d824d05f212e4226814f11b62364467815f05621a442bf83fd0a3619d419d8ab10b62024c164896f120e16dc2a789f30d921ac4499414f92aa01340028957089a1c046a48c6f15b610b40bc87b503e60bc448d824d09720be428d83e916e2334c69d84770bda205c196814f0c7a006c15683e302e22bbc2678bab13ce2b1c19d85b10fd222646b18b5f023231dc3fa86a1039d053e25c8b710cea2b6c4ad8a1d058a358c5af89310dce053a0e7cc6f023231dc67d868f066624c458187be829f31bc56d842d02f21ed40f982f112362fcc3f48bc1013e34ec4ad8cbd092617e467d895f19ba2bbc47186ed17920ccc21589e281270cec558859e809b00ec4aa814f12ae013446188dd11b2024c4ac88bd05a1024e2a48b97039e29444f0861a809b255404f89570076053c46e88db118625644aa804d117a09ea026c04d0126068213dc38112b612d435d87f1092609ec39c829d16921534538409392ae25540a782d105e901366b18955029e0b4431e895707d2334c69d89590076236c5f38c6f15b610b461e8aef158e0aa464187cd009a0afc25d80b9016e1cd41e08bab014a13bc2b88c610ab62fcc4908c270f8e024c01d814f119e23644558d7d0e72062422d895512ae0fa4571868909020ebc24684870936181c567843f08e616ac2aa409396e21eb40298c770156151419880930dea0dac67d8b5b0a76336c6638cbf15760a9a049cbab0076053c46c88ab158e2bbc4aa82d10c7a255c1f48cd31a762f9c24d80d901f62f04049825719b633ec29d42bf92ae00ec61e8955029e0aa402688cf11b222ac6be873903121f346418ac715de358c168863d19a634ec5f38c6f15b610b454289a716e205e442c8bab09021eb43da806b15ea124c029892117e632fc63b80ab184e2a8c2fc8cc719f60cc412b856a854f0a0402e404d92ae00ec22d8955029e0b441f48ac511ba230c19285cf077a0f2415f84bb009a0fa42e783c9077a0c9461e8959158a0364072848d0a22316c34481c503da07ac06b81410832201c15388d6809b11c437a836b009a0bcc16982ce857f0fa42e783c9077a0c944ac8ac5037e07ac1ee42a985a2256456282f90a810a764ad84b509261fc435d84f884f7256c3f88493097627a44d3815709a9093e24683f2829f053c4aa809e842302e405b85a4833b02dc39a416f8af213620a7c14f069a255a0a7c14f0632093a0a7c95912aa053c3e78957034205bc15f414f98de2b6c216814f02f21ed40f9885918c2246c5f38bf30fd234ec6b18cfb12b2334c2cd8d490e02255c24f85ed065a2bcc3478c8304221f34613895b197e1f1c31e84ac829f25644ab8a850bda174c24f410f888a37d43dc410598522842069ca810209021616d81cd0711014e50885db1bea2d7c1ca403b92aa027c0a7895500760b444a98b3b12ad00ee029814f12aa00ec3b485ff0cea12e41fd8c5880a7053c4aa803b021e09ec1f2803b12aa053c2e783250bfe19d416883bd0792255c04283e50b9e0f241de83250cea07e46fb82a70972302420c80b500a502160428d1101da1bd4567806506d6121c1bd8397079a153457f80d3033a2c5417985bc810b00ec08783e512aa053c16885cf064a17fc33a84b908b6)) (q (ReplayFast.packedGroup 6 0x9341cc81ce83530064014895d0dc2255425c867b084e2264221833b02ba0ebc35e81950aba1bd43fc81a90ad1079645a88b71ac60a4a0e7c2c506d602c40598b74803300644aa41c5980606fa0e0cb5b08d206fe6ba832682af0be4162410995b604220a6cb71158e2bbc56d810f175612ca098c7cd1b7d0426563805281e72f0456d842515de30a406685b481e303345e440e58026289c126831b15e62bc2015c49311fe23ca00cc02b034200644ac802b013e1f3c00985188057334c00c870119f62f9c4ac802918de2b6c21687cd00561fc43fc895b197e18f45548aef158e358c28d8c83013e255c0788b7102f2238c26787b518c207cc48d8bf3124201442fc8579149e03cc05c80b701ca35241488c0301562eac02940f38a361fe44ac8aa908b622ac014895d11fa15a4165887d134e237c37a89750e9a19fc3ac8bbf0e721b4c24040f192b20e04272814d0ec22a12072c315053100ae3e68cd300321c0467d8be712b200a46378adb085a027c455895701e22bbc56383811ac6139401584bb017202dc5798ab1188a196c261829901e61bd40848c831a922f045b8817911c603ec5e483db07663014417892118ee02ac61386a1066220141488c030faa2aec247869f16be1acc3dc402b9ac6027c4ac8ac501e22b1c577801911561f34014895d11fa1c0467d8be718de2b6c2168a85008a06fc4d381c116e205e44718c8303d607345d584cf0f6a014c0358af518ee02ac4908bf30fea1a8419888050262180c3028acf17821a64259815707020c441f7831706e61c941c88b7f010e0df4072802a82af352407d8507052104c66b1845b1156334c4ae88fd0e0233ec0938d490522300c249887919b213cc3c2843911e62bac14386b1041d049e04f838111fa0c441f7831706e61c941c882f716fe021c1be802b055603961ef8d6b17f61b6444840d792b62bac64640cb8a9217d436d40bf92ba2bac138878b1172208a01dc95b17fe323200dccbf13f62d7a00cc957003200a44ae80f1003600ec4a982351022068450b84bb017d00ee00d81a100320a8200dc95701e22b1c5778cfb1a762f9c014895d18de2b6c2168d63013e032c6a487011022006c64187cd007612ec0ab8b7102f2216426787b518c207cc48d8bf31242309c3e383cb1756014a01dc01b0f9a320c065809f1ac6255c0788ac715de33ec5f3802918de2b6c2168a8516e205e442c8bab099e1ed4630806b00a62fcc093401b8052257406588110e02254c6a4809f12ae2b146b18cd301e22b1c577801919f623f469d8be718de2b6c2168a4d120e093428d80450dd616ec5b8817910b20dac0d684bb070a1ce426787b518c20e7c5588289057207cc48d8bf30c0e2cdc22187e9060e093c5af85b9007631dc0b887f50d42006c26f40cb80522574065802912a62572065c81112ae03c44ac801908b600a44ae88fd039e12ec05c80b70196144412786890d021a1c0e281ed01ae05044038cc503ca3712065c09f00320a843e68c8318de2b6c2168957039e04c40bc87b503e603c442c8c61123624845f38bf3184e1f1c5b884cf097622ac22d83ef15de33ec014895d0942032c04f82a1094231bc6418c2711561c046b18cd3158e257447e8d3b17ce2b6c3448bab00a631dc055880506622d345ad826b03d2108c0dd87b71ab6091c69e8c0309261fc425180e50739032e0e280cb0d1605943548aa706aa144c06b829a819707b425080cb1bba1ce439d8ab101ae201c0ba86f5035d07966ce8b96839f027c00c82a111561c044ab80f108b61f346418d6319a62b1c5778cfb1a762f9c014895d18de2b6c2168a85134e2dc40bc88591756133c3da8c6100d6014c5f9892118ee02ac61386a1066220142148b5b04d607a421181bb0f6e356c1238d3d1806124c251887909021ce428880cb0d162aaa098c95915c628dc1cd8b4106e604b44b8412798ee01344908c270d41039634589e4803300a44ae89530031033e4ac8b571509025e5ab8044803300640d080190f9a320c4ab80f1158e2bbc6b1881719f62f9c4ac802918de2b6c216809709762d5c04f815716e205e445884cf0f6a31840f9891b17e6248461387c7009a2eac029409799a600643e68c8312ae03c45638aef1ac6205c67d8d3b17ce25640148c6f15b610b45428b7102f222c404f84cf0f6a31840df81f312362fcc4d38649175607ac4908c27039a014c3e38c77015620140268331169a0ca45ad8bc10966049c67d8c6f18ee320c61380ab06622d6c02683ef1a7620145a68bab08b6027c66987cd158e257447e8adb1182025c17b808701b203942468511049e2cdc24084b7088a033c35b869f04ca209c3ea822716be0eac1494127858a2b4c179812702620dec5c28b5f13f222041c687d50525055e04f87cd190603c45638aef19f600a44ae88fd17ce31bc56d842d15c603ac34487b51756093c0f7806b15ea24845f98c270f8e0134029841d16be110c2a588990f362b9454085228033255c0788817005225744ac8019142e12ec5ab8917017f080c39c851b15620b2424e89ed0b1e1a0434388030a710066126895701e22b1c5778d63102e33ec014895d11fa34ec5f3895918de2b6c2168cd30a36011425d8b571562352438080bf16e205e4458809f099e1ed463081f312362fcc3f48bc1179210ac63b87f50d42) (ReplayFast.packedGroup 6 0x1c046a48b7119f623f400c81831a762e5c15e854b149e2d7c4f186e700c9008e4aa80190306257447e80530cea12e40498027049a0e6417c811f008a05d46048033124a01dc0e7836b16ea205c0118ab11866098c5528981082e0b2444388890e7e2ab4494405398de2b6c2168bab09de029401a817915ea246c5da8955013e2dc467d824d197e256c00c895917ce13a45f98aef099e1fa456385f9012e352438080ed12ba025c4088701197e31bc56d842d1756029401a817915ea2f9c5f98959049a13a45638b71099e2bbc4aa809f176a33ec47e801903060fec48b82031046358c029877918ee278c0698b5f01ca02f2076ccd30c7a011449580330172358c1138d3b057a293c02989e2817b352465f8c6f15b610b427780a502f22bd448d8bf30fd217e45638aef16e2256c4aa8d3b067e331c6688b031bea11145e084b2812f25641268399012e0daa01ac955006a19d44ae88fd0032060c49384b901260e8c0fb8954806b0e8c56d842d175613bc052895d12aa23f41268cbf12b631bc4ac8be709d2156c6198aef158e03ac57a8bb517e61fa42fc80bd102203b40b1892714c627fc39c803501da0e8c4ac824d06de0e144938d3b12aa02f45318c1f1ac6058c4ae88110e02352465f8adb085a2eac2778c6f17ce156c052895b09d22b1c57780eb15ea2fcc3f485f919f623f400c818307f6245c41187790762255c4d5810517a627e40c98301074904160698b5f185200544318c7713c60cfc6638cd1088a2f04696403599a618f417c817512562e6401a8289149e110c4f18b5f0209034e2a586850ae627d406940ed92aa027a05ec959012e2932058cadb15de2b1c32b408592b632fc0b740359a921c0401a407f999634b203bc39906220daa01acd6319f6249c22a4029816a0b12013c8f7112a0d4200cc019005225744aa86750bfe23f40dc80bd12ae00d417e802912ba00640f78955000a009c6b18c8318de2b6c21681a916be10943da81f305e2246c3e6892103722dc437388fd0bfe334c4a88cfb17562ed403b8957006a022417e801903de25540dc802912ba2124157807f19ae084a03fc1ef19a618f401387cd190631bc56d842d03522d7c21287b503e60bc448d8921003225540028b710dce00d417e807f12ae0fbc410817113ce309c3e3892b17822eac696808910920abc5878bb5179200a467d8cbf00a2293c5ad8469010a0d5c1438bc5156a2f946d5844501561a7c60181e4810b18f40f78cd3004e2b6c0d48b5f084a10b4178801912aa00145b886e7006a0bf403f895707de20840b889e7197e014452787cd190631bc3da81f31236248461387c7125633ec5ad846917822eac69681f9176a2f24014895d1ac617fc33a895118fe0af40df8d3b180602ac2158dab17ca13ac1ec8085024d01de6a4870110220ff40588c2700ee2f045d58bb5179219d403284b9016a116c049850d08c6086452f889280ef1f1c63b80ab100a01da05ec95b01ae124c2a1861881632f045e4882f1bea26a203bc33116b611a40df8c030fe2124c5758b6913a60abc1f88d7a80cb22ac5f28675103e2e1c5368a5f067629642d38aec806b00644aa81b90052257447e8675097201dc5e08adb03522d7c21281ef00322554002885917922b1c577802912ba009c6b18c8318de10b43da81f305e2246c3e6892116e2334c67d863d175612cc20f8c270f8e24ac0a68c7701560cc45ad84690056300c05e81ef003225540028691067631fc6378adb03522d7c5e08b7115de2b1c0a68c77004e320c212842d05e2254442c8bc9175612cc20f8c2701560cc4669863d0f9a1ed40f9891b12421f1c4958cfb16b611a433a845b005225746b188fd0bfe300c058828d17ca07a44558423019606ec3db8d5b04de34f469d8311070200d40328462817b352438081be80ef256c06b87f108f61b0424980ed103602f42a18077184624943ed821f03c2223c41d402b88b612e40dc85ff0cea1fc423d84930056335c5758b690fb6081420881e1114e2d0c10786f10d6105362098a6d027902c665f863d00322b1c01480051ac62f0466980f30156300c14988b7116a053434f402780322554014895d11fa08c44ab8027011206a45af8adb03de00644aa800516e21b9c637842d084a1ed40f982f112362f044a8811f045a2f946a48bf30fd22eac5da8bc9085631dc3fa86a103de334c31e892b18de00641fe802912ba204438082f9049a06a44a88cfb008a265405880b3044e358c69d82bd149e278c65f81b9038908c64ad8c8d092612fc3bb83fd04c907165758dcd07e21e92013c2f9049a07bc00c8955000a2dc4014895d0bfe19d46378adb085a06a45af84250f6a07cc178891b1782255c669895119f62bbc56384b90676358c28d8045156224c4013888b17e603cc52c87e918ee1fd42be857f0d42035c402863d059e0714126895d11fa0e6415083711866205c4f241c59a9202fc65f89e31756293c2598b5b021e11a444281c4817f257425c8675004e302449185ff008619f44088a590afe15f406b88fd101e2c9c12e8aeb04e202fc28b87a513160a942e186d9111e22944338a990b4e0c7a117c261160210fc37641ef803200a40dc81ef12a9089e009896083ef23f4126851b102230cc55889e4811b204448b8203011a157c327895283df0ff429041cf8606)))) (q (q (ReplayFast.packedGroup 6 0x640c186910dc2116c2fa87411ac62d7c20486e7197e34d42fc8c6112562fcc0288021009a19d41888d25050901366a481c11806204403280aa80672554011895d0036254c1c08957003206f40da84b902fa05fc4aa8023000a22ac33a869108b6002423085f5118211ac3a085cd026a0a142b485df088e23d447c80da80372554011895d0372006c1fe80d680372554011800512ba00cc4ab801b070200d402686f50de2283425c8052809b008c25c804c80a7008c4aa86750032060c1288923124a004c45581b906b2116c35189a5090e315c39c85170a2a1b3436e874f10d62334358404d8066004c4558955004619d400c8183067629641d789dd0d521b4c2898341133500d61c08311006a1bd41b64035804612e41f78034803725744aa8023000a00cc31e80130f9a320c56d842d02f21ed40f98c6f17ca156c4908cfb16e2334c00c81831a761c044088d63004e006c4ab8023097200da00dcd4907b62fcc61387c71256013415e806500421b9c00d8050807b27ec65f402792aa008c1fe8811004e19d400c81830de22b3c25c856f090e249437d8c570e2607fc38186ff09ad00de1f7803592aa008c00988ab0cea0cec348845b075e1aa40d78513011602242854033804600640de895d0026255c0be817f118200d45068032806b00640be817f1182255401188ab037a19d40c188fd0972317c4ba82c4806722ac25c82c5100e0bf4494873908b63412018cd750e020c82011c01912b2008c0c089568047004c0d08955004600c455d8950806300644ac895702fe05f401880b505fa2304162403180261f346418be718de2b6c21689590032255c5d584ef0ab62484052802308be2d7c2128af517e6309c3e38bb50e0205fc0be8d6312ba25540c18aef18522b1c08488c118ee02ac4028331178202c40188d4919f6070402687d507021394327869f15e611140878649058a13ac0d98b71039a0a2a018c8110d8221e42488ad3052a0e0432389a30f0201e2014cd630579008e01180130341008e4ac801900460bf44ab817d02fe2304014402392b618f46698013197e2f9c56d842d00462d7c21287b5158e2bbc614885518c22fcc0288a4f0f9a320c63781f30ab624842fc892b12a225644aa80191ac600c469d870112ae05f40bf8bab118216140848d490156331c12b8469037e33ec601403192b618f46698013197e2f9c56d842d084a1ed45638aef185221546308bf300a2293c3e68c8318de07cc2ad89210bf224ac4aa8429175604240558cc704ae0fd467d8c028047256401182fd0032255c0bf817d118200a2011c01912b2255c0bf817d12ba25540c188c10d0a110c2a5889911fa1eac24380230aba1fe42b484cb099210cc5798361161600042b98baf0b5a04fa011c6bd0045004e009895500622aec4a840318066004c4aa8031097e19d424987f10032060c25c8cdd121a220a019c0350e6631bc00c803500262554018824d0972287402c8c7700662f9456d842d000a05e43da8af517e61fd40f9855b0fd21a8424987f10cea33740c182510d4a352417c82cf1ac633ec6698d3b121a1c041b48c5b0dda00dc19e88cf11b230ec52d40378666149465e828704fa1e0c02e8a62806b00c44ab8035049a01dc12682f912aa004c3f88045017e0b3a01ac01312aa257447f8031097e1fc400c8183008a1b0423d84bb101e20441fe8de315d61aac4e94033806200640de8044806300c44ac801912ae0604009801903062d92018c01912b2255c0be817f049600c41c084e515e62bc2018c2f912b233ec5f38c6f15b610b400c8957175613bc2ad80a50026255455d8b5f084a2bd45f987e9006232f42fc8ac719a605f40bf824b1ac606044ae84930fe234ec16284bb0aa202d45148d4901e6254c3808c7713b6201437682c0806300644ac895702fa05fc125801305f2140457982cf0452364a011c6b701a5004e009895112aa008c4ac86750032060c25c83d48027004c399802317ca31bc56d842d0032004c4ad8959006a11344ab8bab09de156c0c28d3b049a0ec425c8cfb1ac632fc0d68bc1006200f44ca84e116e205e416d8001065a0f6c1b586eb17e60e7c3f489f90bf21abc63b89e300322eac4aa89590cea2f944ad818318de2b6c1ea803716be021464486e7110a0f14222807f0e6100c6009802312b200d45e08be518de2b6c2168019089a2eac277855b014a34ec25c89550cea060c1268cfb1ac632fc5778571158e0cec34883d518c2379c5af805917e6195c63b87e913c617e40198085110a043c2228b7100622cda01ac013003200d434780b3030e255a01ac02317ca31bc56d842d12aa256400281790f6a07cc2ad8d630cea004c65f895b0032060c42c833b09720f54630805917e6146c39987e913c62ac469d85f9004215e42148cfb089a2d6c1b18033876e241c6ee4023802600640c089568043334c31e8a4e80272554029867512ba009c01a809f175609344ad80190972008c009895d004620444aa8019030623f402984b9004e093429e89170cc224940468303185619f43dd88648027334c17c811f008a05d41678c0900660b6c492867d0126004c1c08227031a00840c78a270dc2076419b8133026e01a40eb409392b618f465f8c6f15b610b427780a502f22bd448d811f17ca2fcc3f485f9125625744aa8d631022) (q (ReplayFast.packedGroup 6 0x124c22d86751156004c25c824515e632a466a80611616012c64f82c90caa05f204cc675002612e4463844b0d2219b202bc959024e015c108868e80af25640098245032611b401b80b90e6a02640c98057024e063c65f801481332c444ab401592ae1c040098959048a00dc23680b90e6a061c27d82f305f634ac31e8adb085a2bbc56380310f6a2f9c67d8cd303020fa445e816f15c60f0469d895517562d7404c8af5011a30a400a89f917e628e401c8b4d154600845ad826b0d3a352462380e5019a108c4b28d5914e62c0466d815b088a2f04058419380ae049c4ad818f03220cb41978de512ad06464ac8b1112ad063e0c4818f065a0cbc6f28956831f004c12288111a8a23ec5b08a7f0ece1ce44aa89590d0a124c4ab81810b42188421b8cc0830f004c1228379069d015e0938959002625440c382e90d1e015c0ce4187802625444ac81870c4e11b20c3c1270212256c19e895112b2004c12283770c4e017466a859c82df25640c08df30aca0e3a084ccd315b610b400989591a562bbc56380310f6a07cc5af80b517ce2fcc0498cbd12a230a40b7816310c62a8c05f88151a92091467d870106ee307c31386ad07420b1c0ef8d3b02120b7c15c8a4e824f25640c7868f016e02e439a819112b2063c34780b701721cd425d8013009a1fe45c181871022049c4aa41919622255a093c95b13aa004c122854b024e25bc5f0836c831f004c4ac8187048a255422d895703020fa40c7846d05b200dc45e80b908660a3c5aa418f92aa061c55d895a831b256c24989590026091431385c1177e04420c3c01312b225440c386270d1d061e5f38adb085a004c4ac8d2b15de2b1c01887b516be02d45f989510e022dc426781f3048a33ec6698c830126061c4aa895112b2004c122862718220fb4163895b0ff20cf4361805c830f088435686271a9234ec1f682c5058e2eac03f8177997a0bec16f80dd017e0424527820719ce0ad466d81771606056a0baccd30c7a05d209fccbd027d05f60cf85cc81ab34bc12c80d482eb1f3405e411f990634a408f416f82c62eac1204151997e2d7c4a8815101e6056a0a8cac715de2d7c4a88b7117822b6c0878bab016100ce019895c8157334c5808cb319ce33a415a88b50fba2ad4055413f82a2038c09f415b990612a20a8ccbd12b62c04334813e826f2f045af8be7026d04fe64183e080971b3402541318416328a026c23d1c0100d65af8adb085a10943da80b517e6320c6138951197a04c44ad803500250076641801315b6013400e8d12827b0cf40424137888a2eac0584135883a00c440f813d17ce00145b840f1885a00c43da8af51782107407889e71bea20ba093c6851a01047e3e687568233085c3c6883304022772088c95b092633544d38cdd120904265ad84691272034c0848422820b04146914109988e03940d8410582322c0c63c83ce81f325542ff80f881db16fc205822481d735740ea40e99aba1f12072cd5b1371037e69f8d4a81b731e43fa40d39ac606da067cd6303d103366b188d081971f1c10d40c5906a086a05fc5f9043502f63e3892a816b033463040b3902e0db2055c40f07ed009e0138958812f032c4aa400d801e003200fc0c5003d024e21782e4811b01ac17240858502017203fcbab15b62d7c2128bb512a204244aa40778222341a032c1510c2d016633a895b09261874335880b0bf5014e00987f10ee1009e25c80130d220d4c0138950809b320c3dc884e807b124c25d84b70f0a303c4e880e880372554009801b11fa152c1cd841b10221a14110824506de033c619889d0306368c61b843d09e100de05b8400806b293c1038ce719d229dc66d87e30aee325c6638ce5171100ce3bb8d5e806303ac0bc4027870e2b4a00ec01d04d1008e12283b508da090c579401b87360c4420d401983061ea2009c0130342255404f8019030625540118027006a256c00c818312aa004c01180050036009c4ab803118de320c56d842d02f228fc6138675084e016463b80ab06621f343da81f315ea246c3f487c7100a15244d688730c8a34ec2148cfb16b600cc6b18362806b24341b44033805e0c946928b96806315240dc867511fa06440d581891ac1009e4aa803312b6124c00987cd19062b6c2168023000a05e43da81f318de006400d895703022f942ad892115ea178461387c7135a009c33a8183121a26ec0188d49064a0dac1aa84b90d22116c479863b0a5d00ce31e80130f9a320c56d842d12aa008c00281790f6a07cc63780190036255c0c08be50ab6248457a85e1184e1f1c0138cd30e02308469d80330032255c00d8023137625541fe89ad0cea060c1928d250972317c01b8acf06d6121c1aa869108b623cc29786cd10e21012019cd491ac633ec1868991007a0162013c01b0026008c4aa81890972006433a895718f6233c46180330036006401184b9030200d40138036806700640c18955004619d445583fd056e37ec24388f28063256c24981830cea19ac0ad8cd3197a02ac6638cdb18de320c6138c770662014410d895b0fe233ec6b184c716b634ec234822f0061006e01189550cea00640c1895d003600cc4ad849311fe0662019c95d12aa008c002803300261f346418adb085a05e43da81f318de2f942ad892119f618f400d80e301be18cc4a988ab12ae297c5b88cd30cea) (ReplayFast.packedGroup 6 0x3022019c013048a100a014c95515762554014800512b200544ae8013048a20444ab81e7006601640b18cfb11fe124c1c38de106de088411f8d4910f200f4272831d17462bcc166803f013a19244e88c0f0242372a00cc9550d0a079c2498a7f0a96006430b85a11a0218b201ec01512ba21e43e687f115b625545778ac716be04d42168bab014a00c457a800517ce2fcc6418ddf00d601b44ac895703ce23fc66980131a76254c380803d0d822ac437680bd169a24e40678423037603946238b5b149e047c09b80fb0e0a078a026c079002500a64aa8abb16be00544aa8aef00260e1c5d58245016600cc5e08457005201fc5f34029802a25744aa80950026255c5e08adb15de2b1c0788029170632f42168bab014a00c457a84ef085e2dc40a6806d19a6043c06d8a7d017e0132014cadb15de2dc4563814d1906377c2168bab014a00c457a84ef085e01b4009824519f6255400a822108b235240298139006e11b40ba8be70172043c406811f1a760084380802880a72b6c5778b71158e05346418ddf085a2eac052803115ea13bc217806d19a632f453e80bf002a25540098387048a02cc0198c8315b62bbc5b88ac7029a33ec669807f17ce043c0ad8cdb046e2d6c23480130442352422c824519f62b1c5778387002a2b6c5f3805300ed026667d8b5b0026091400a803708da05d405c8469101a34ec380829e80d332f40ad8cdb027d01360098b83197a0e1c122836f073e06b417c82670442352467d8ac715de00546698adb009a125416a82df017202dc4fc84c31a761c045a68939019e108c0dd80e500d2311a04ac9590bfe3442044c0cf01ca0c2a03fc01512ba12e433286750bfe1dd462c40779aea01dc49e84e5063a033c5798423058e0b1432481bb05aa0b7c17d81c906b6039203cc80d16c101de6ba8d3b0e020f5a029cbab00a62552033c0df01d6108c0dd80e90e02356202cc013070e273202bcb5b188e0392029cb0108ca02aa013c2070042336c65e815a802b004c00a8b8312b601343f9824505f22e6402b89550926009c4ac867519ba016440b831905c6014c03c405992aa015c00a802712b20162013c01317061a3c12282f91732256c02687f3004e02dc05c87351622255a013c95b12aa124c46188dd11b61b0c3cb806700262bcc1978b63004d019e0858958804f254402e84dc802b009c00a800512a900560138015065a0cbc6f28956802b06440138015000a2552030c187002609141b6836b07062d2a00ac05711ba009c0308b6312b632fc00a400b881a002a025c0ed0819009e03088ab00ae004c122802700ee15d4025895707d2019c638808901a901de02b8061004e2554009895912ae17b4588832d15e60fb455d895a80cf25542ba8685002612e44ab83e91156091402c845b0d22096440b8319012a0ffc4a486cd14fe310c4ad820905b2282c3a7402792aa1a1425780671186236c0c488ab12aa004c01389591a56116431383b707da116c3c2818c80cf255404f406192a2004c1228bcd00ae01844aa800500ce2564009832d065e2bcc1f6810880cf25644aa89510026091446d88c31822189c1f682c712b61fe424981a680c3004c4a8806100ae009c56d842d16be10943da8bab15ea012c5f28bf3011a255433a8b710dce320c1228cfb19a62b1c3488059065a0cbc19283191ace352469d8aef0e0201fc6ef806702ea2d3449c80d3084606c40728c4716b6008408f8b031bea11145e0845680cf2d7c56d8b710dce01fc380845b085a10943da8bab15ea2fcc04688ab12aa320c4ad8cbd092624345df80dd017e2d3449c80d3084606c40728c4716b6293c37683350fe201da02cc6750026231c2258a588097255433a80130972091469581390cba194c22d809512ae0fa42f6825916222524196804a804f255433a8013097222ac12285ff11b2233c0c488db1186019c02c869108b61a8c01384870cd618740cc8d7d11d6286c403863909b5016600984b9048a288c02c40679186236c00984b91156091469581390cba194c22c862717860edc22d811080c32b6c2168b5f084a1ed45d58af516e21b9c4a88c830026091467d8cd312b22f9c695808d17e62bbc563807f00c2004c4ac8d2b08b62544455895500ae062446e88db1186116431383b707da269c4ad8d830319018611086ad0c4e352469d83ed058a0b1c380817680af015c030800512a9018602b80610aea19ec00984b9048a25544558099102e0cb419783190d22255c69c841503020fa409c8ca910a2256c53f876c80c3015c03080b500ce2552034cb5b149e081c53b82b519b605c40824067865a004c1978d390632205c02687f905be0b545c1895b05f2057c4a883870972091433a8d110546124c59389ed121a30244d88957030633e466e844712de01e41b781ad07d21ae4317839f0e8a309429f8b170c26019c034855703ae06940ed81fd03f502d602b809912a901860098057097209144aa88ab08b6018409c82d905460b3c67c88070da6139a030c05712aa19d4009824501321a4425c832d065e359c22d809515b610b40bc87b516be2bbc56380b506321c0469d83251a92205c641895103e633ec669895b197a124c486804b17ca30241518bf301e633e404980dd0d7202fc5648b4d1272034c21181b101ca311c5ad8a4f029e1bb2025c95512b6))) (q (q (ReplayFast.packedGroup 6 0x2594211402394f2008a012c6911455005622d83b91b6a2d12009ca8b12ae00dc0c08013039602bc0e381eb03ba00c400a8323133e0c641c0825304aa0dcc46283e913822a3c537895b05ae00e419e80630686017200ac015006200dc4ab801301420d6422d88ab0302072c05781c703da0094015802512ae00dc0c08013039602bc0e381eb002a091456a8c1108b22c8402f878f065e023c1d383a901fe03f2015c1a107d211bc428802b08b622ac05784b9077205040378b450dea2af2015c95b0d822b2401586f504aa00cc6d0887d007a2b244ad833d14ba32e401a806f1556122c395843501ed00f623b85ed16aa0d9c11d8087014e0df406381a300b61d52019c45b115633bc6b88d14805700544ad835908b622ac0578587058e0b1427382eb0da61d8c0b088ed0a0a122c0928a20804b00544558957006e060400981cb015e071c0f680a1006215d44fd895b097229241dc86f51455007e4a883fd003e009a009c01312a2255c012895b118a27ea012c957004a09540194025815e2922009c95112ae004c012895b017627ea012c0af1b61004e00a8951095e00dc01884b90bfe15d44ab8181015e062445583f906c20a9401288bd0bfe254433988fd1022004a012c95b11fe0cf424584490f3a04ac25083e900561a4401286f50d5100ae455845b0b0e083c015403b812e24541734037806e09345444039802a116c34888ff0aea19cc2bd8479091216445ec4037802a00c41ac895d006e003201ac2eb12b61b0447f8db70226122c01a4037806202bc00a8ae90dca201c348845b11560d6427386d30d9a05843b6865d133604a456e40358de6013c567403392ba060423b80710e6900c64ab80af0a3e027a015ca8110121b8c0f68788805314741ba40278bd20a92012c5d7089d008e6698cbd09ee081a00ec44102b9006e669863d1a3100663e68d22802b255c02a80af078626340bf88c103ce070c06882c68027152c54f889908820832002c015000a2e0c0094005800a068200ac0050f9e2552006c1b901ad0016009800d170600144ad895115762552006c00512a200544ae86e1000a2d7400e8951002604e40068005002600744aa895116e611b2006ccbf12aa255c56d8013128a30a45d58425178228ec5f38039085a029457a8bf3154600840468c831bbe05d467d8b5b08d22b1c0588aef0c7a00544ae8cd3001a2c0466d815b03e211145b881b309d6006c0308d490131003600a8013004e35240118019069234ec6aa800c803b00144a889551576256a00cc01306fe0914569400d860a0072002cbc1001a256c31e8cbf00260e1c56d842d175602944aa801512ba334c67d8a23170611b412282d915de12ec1678ac7100e00c457a8a3b000a004c006895b003211b405c80b7101a1162002c95917ca001433a85ff001202345f984b318120f5451c89290f7a248c5698151154600946a48cdb0b16119c014401d851a022200cc013001a256c511824505b20b3c403846d09760e1c4aa801512ba23f400c87011a762eac5e08adb002600344ad8a2315de2b1c0188a3b085a029457a824505b20b3c4038b8319f618f465f8955002a2574669813917ce02345f98a39169a08846a48939019e108c0dd80e5188e2d6c5278aa30f7a02c45af845b051d00664ac80050cea17fc455845b0d220dbc04b80190e750036006801512ba2554009802b003a0032015c959144619d42ff84bf007500766b28012801b25540068959000a004c00a895d048a0e1c2ff867514b20d642bf8aeb06de03e425c8493003a0b641678c5700321ce200ec955002a257447f84930fe204c200cc6cd1121003600e895703ce2554002801512ba23fc2498013070e09146f0836f0032225c18e8af3174633544e88a85007e00342798183028624dc1c5401999f6004c122802b05b210cc5fc82211a9200544ae83870166007402c836f12ae08fc0b1895511fe116c0a480190fe2254c01e8ab109ce18143c085ea8057004c1108d49048a007402c823f02c633ec4aa8abb12aa00544ae88ff0fe21b0422e803c805312f458089391aea0222013cd75127a033c21181bb0e02039200ec013048a0e1c22c8c1115aa007417c8b8304b600d4272831d15e6055a00ec01512ba004c1228ad51a9211644ab845b115625542498387004e1394019831d15e63354015801d00521a2433a86488053004c27987070e3225d424a401d9a92009c67d88ab002a2574014895511fe124c00e8be71836197c07c86750ac618740988503119a0ada01ac957115600544ae802912aa124c28d8045012218fc25d88cd1562262c15b87e30c0d00ae4aa88ff09261a145b384f3087a10dc2c6859715d61e54032401d99a6320c5d58adb15de2b1c0188bc1147610b40528af50966107c6138b7116be053453c84ef012632f455180c512aa00540098035021e00745ad846900d222d46ba893d00ce033c45b842319ce33a453b81bb0fc60d7c072402795b610b45d584ef014a2bbc563803115ea2f0451d84b3083e024c6418cfb16e2133c00a895d12aa124c6698d3b0e0200dc6ef89fb00561f345af8be7021e047c0658b4d1272033c21181bb01ca311c0138b5a806f2eac0188bc114762554215814d17ce31cc5af40338026091401b846d01720132014c955002a257402980330051014e4ac86750972) (ReplayFast.packedGroup 6 0x17b2013c0010e890096000835c804300042cd401f8002322200dcb1912b90066370895c802f1ddc4ae40118eea2572004c8fd12b9001e003847712ad001e4ae824505c20cb419789cf058d00064ab80050002004401c89591516062400f89548003001c00c801111f60cf4408803912b212e43608021004e061401586f5048a00241f483c1005e1a4422d80011156226c1c087d918ca28b40898cb509c6153443787ef0f220c3c01485570a16172409585e319c5000601c8959005609141268007004e00bc0108691030a00941f483c1000200240c486f5002e0bfc00880050d82006447d833d102212e42c183730062009c017845b0072256434881851a06006a018c05d068a138c10e8223046600c422d86911022155c0208d771a5e0d2c2e4897b133614dc23f8cae80630c3c4aa854d01ea254c23a89df10de00cc44a8029100e142c0458d30805f00d44aa4027804e00ae01580050f96201c54580110d82001c47d881108b604746a2899f107100ae00287cb100e000401080070032004447d833d102200e44ac84b906d600ac348845b1bd200bc010803912b21a4400287cb100e2a2c004818900221b0400388fb102212e42bf8d45133e14dc41c8747124614b2017c8ad1872164a015c03512a9009e0108011000a1b0447d8001102200e437a8253049a26ec46089cf03120bdc19e895909721c5c4aa837d00ea17fc43e8081113e13b445588cf0ef9008600880050d820cf40108027004226ec37a8011000a1b04003801911f60cf40008811020200946fb8c1d0fe21f5c2428a5d0576066c592858301ea26d42c040279182020c3f88074804b09344dd86f500221b04003801911f60cf400088110dae009418789550a9a03d40c587d90b060a0a012c557080d008600280a318e1006e003889900221b044088c75190a2552003c011000e001200cc955000a0b74008833d102200e44ac84b90bfe05b400386c10032062445583e9183a007c348845b0036233c488852b1176020433b84ff0c6211244e081ff01161a2c0d7401b8032000400282dd183a068401c89590d2200440c48007003e12e41fe802707d20cf40b685ff11f620443a389230036201c3fe87cb13760f0409e827906e6235c632808b052e142a00dc8ab08b61a441f483fd0d8235444cc850509ce1a34678855313820abc019803103fd006654580048023004401a895480230014545800116e200bc5af8951000a256c0078cbf19f61c0401c8be512b235240c4801112b6001416e85d480232bbc2df804b1b860044005899b05ee085439a8d3b089625545d58c6f15ea06845f98093007a01445a6802112722d6c01580190035004622d803912b21a4400088ab102212e469785350b96155c0e98011000a08544ad88110072256440387cb150e26ec1978955131e17fc210830f198a31aa008c0111afa2354467879280231a443b6400f801e0044012402f8072256425c8691121e2552012c25502a500060008005049a2a22000c001006e12e44ac4001807e00144aa804f064a014c22d8001042a23f402a88ad005e01544568955000a000410a88fd006e25642ff804f11ce25444ad805308b61bd44dd856705fe040c195854d004a026c0228059000200dc01f805312b600144aa804f1376159c012821500aa2564192832b0dea22b433a895514062254447854d11fa116c4ac85ff11ce2544604804316320a1401d88d9023603d408c804d0a15016633a8c0900860a144fa892311b2129c520875312ea000c0e8402f8f96201c12f81410a123514017885f020e2792026c2390051009601f800512aa000410a895b006e014c12289bb0ace0154195854d072e0e444ac85ff009e239c4a8814b064a0bfc1b286f5115a23f422d83e7004a280c33a8b19007627d426884d30e15009647e845b006e25642ff88e712a2001455b857f086214d402680250b96011c33c8831100e20040b9870d181635a202ac955000a000410a88fd12b6014c22d803712b217fc02788e712a20c941b589bb0ace0bfc19581650a9a0164000895b006e014c4ac89550bfe001402788e712a20c941b589bb0ace0cac2a6821502ca1bd447e805f0906126402a861a80bf23f4455802f12a602b46cb884b0505016655b857f0546108403e804d124a18c46cb405582aa142a000c053006e25644aa85ff000a013c4738951064a0cf447f80011376051402a83130ace02141b981650d820cac0978123025a165450a8d8880ab0b444aa405392aa001403d82d0809f00dc3488958809b23644708792808b00dc4ac88010ed205845e882a4807f00d44aa4001864a00141b588ad000200fc40387ca807f116c42f84e680632b3c37f811b0f4500061928001115a0daa000c03912b20004018803512a900061f3803912b20c9419e88fb000200d44aa4001800a0d2c697845b0d2215d42be836b0b92351402e86c1032e1f2c403825f0db2255400084c116fa1d94245892912d6045413a803e806334bc2ba803080031b0447d833d156e2b3c152854d02d200041958a34807f0b24107879c807b1f346418c6f19a6309c05e80cb0c7a0f4a01cc9550026001201bc0050026255201ac005002601544ac4031933e254200ec0e111320072013c361004d00665e08c83147610ac53c801880470084011402b9aea039453980cd1ab2)) (q (ReplayFast.packedGroup 5 0x1f2c4038c8d0de600d422d86f100622564348812913362a52000c03112b200044fe8037000200c44ac857d00060032000c8ab0002153401a803112b20024348845b0006256c0028741000e0cb4197800f139e06841ac8033121a1b0443e8da1100e161c394836705ee002c3698753094205644ab400b8062256401a8359000a255c4cd862b005e011c0648132800f0024000800312b6001400880070f960954129802512ad001e01a803112b21a4422d87410006201c4ba84e70eb2045c25084c11bd207d44cd816102ce34ba000ccfb006a2dc40048aef0b7e002c01889590d22000c65e895b17ca00140d08359002a060c009800700420f6c40b8319001e35245f980931a7626245af8051121a1b04380800110e6370c5d0881f006622545c28b870bca331200ac03112b219d40188959001200d41ac88ab0d22116c001895b002a000c4ad8005100e1f2c4ab802f06fa0f1a00ac0330bea187a008c10d12ad003e18c89fa8013002400280a318e2095437a817b0006256c3f8800f11561b5c141801101c6255c2a9802d0049004637a88ab0dae0a0c001895b08fa255c017837d0c7d003e001800912ae00140518c7104aa05ec17e895b0fe2307401583e9005226ec0178b2b004a2304013885100e60df406480c7102e0d9c360863f13ee016a004c00312b600240088017006225644cd803112b227f401b4009991a000e455803112b2007c4fe800500f60064348845b05ba12e4001800f0cea027c00480e70eb21af4024801512ea00fc54382cf090e006c1228c6311360652004c03500622564002869108b6002433a89fd003a133439c85490bea188a00ec03500622564002807b0d22116c25c80090cea27f4285801d006225644fe8675091a051c19c401d812e0b22001c00f000a00c44ac801f13fa027c06c80e10006114c00e807b09721a4401b83350a26290c65785a9100e0ee41418a870186030436c813b0a1e03bc255400f800a01ec00286f5061200c44ac809f08b61a4425c800f0f96201c5218141004600143e58807003e00ec44d8038807726c427386cd0075008e1c0880d06d9007e4ab8023000a003c01889591156116c34883e900522a1c3918807058602a427389990e6a1b64678801f04e62daa011c00505ba00c44ac84c514920b2c37a880707fa00c44ac822a8003320c637803d00462d3449c8057000100be014823b0009007606c801c8027231c002801312b10006000802f019d00fe01886a28077181c4ae40399bba257201bc0310759000600084228063004c0024001837600040d840078002001a006c00d12b900be00080d2805700040b540298002) (ReplayFast.packedGroup 0 0x4aa8001000a093454440018006002400086f5000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4a00400a00000408000a000000004000800088400000010040000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4a00400a00000408000a000000004000800088400000010040000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4a00400a00000408000a000000004000800088400000010040000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [42, 52, 82, 87, 91, 107, 122, 157, 159, 175, 182, 205, 207, 218, 229, 231, 234] 0x4a00400a00000408000a000000004000800088400000010040000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 21 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j13.mp hpred)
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 41 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j14.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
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
    exact (j6.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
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
    exact (j15.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
