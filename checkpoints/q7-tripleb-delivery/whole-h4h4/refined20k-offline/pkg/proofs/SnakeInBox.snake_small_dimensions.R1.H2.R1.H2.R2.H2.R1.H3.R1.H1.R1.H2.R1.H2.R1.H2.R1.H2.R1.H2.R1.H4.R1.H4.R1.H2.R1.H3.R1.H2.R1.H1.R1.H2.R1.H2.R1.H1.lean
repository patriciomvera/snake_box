import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x2bd)) (leaf 0x1b62ec4d88b)) (.fork (leaf 0xb613c2580b) (leaf 0x1be36c4f89b))) (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xd219c32849) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x1b61742d84b) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1ee1dc33837) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1762b4558a3)) (.fork (leaf 0x1a616c2b853) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1021c437869) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ae324638c3)) (.fork (leaf 0xd619431823) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xbe15c0f817)) (.fork (leaf 0x15623c45883) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3785f0a013e2684b01e)) (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xda1ac3282d) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1ba1742a84d) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x5702e)) (.fork (leaf 0x1021fc3d877) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0xbe15c23817) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x114a27)) (.fork (leaf 0xfa1d439855) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1a233c64851)) (.fork (leaf 0x1ca1b432845) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xce12423843) (leaf 0xda19426845)) (.fork (leaf 0x1aa2744a815) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(start h 6 (by decide))⟩,(up h 77 [69, 93, 109] (by decide))⟩,⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨(up h 22 [24, 54, 86] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 85 [86, 81, 93] (by decide))⟩,⟨(up h 41 [43, 45, 105] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 89 [90, 91, 121] (by decide))⟩,⟨(up h 43 [47, 35, 11] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x2f05009d1342504601c)) (.fork (leaf 0x3303605009a1282200c) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1b235464859)) (.fork (leaf 0x1d61b43582b) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1f22e45b839)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x3b05e0b015a2904602c)) (.fork (leaf 0xb215c29847) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1e61ec39853) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1de37c688cf)) (.fork (leaf 0x1ca1d432863) (leaf 0x103e00260))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xde19c17827)) (.fork (leaf 0x11018f) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x14227448821)) (.fork (leaf 0xe214426811) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xe21bc3382f) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xbe15c2781f) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x12222408809)) (.fork (leaf 0x14622c41803) (leaf 0x15d6b3564))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ea2d452835)) (.fork (leaf 0xb215c2a819) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0xf21dc39857) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1b635c69893)) (.fork (leaf 0xee1a433827) (leaf 0x134838))) (.fork (.fork (leaf 0xb214424809) (leaf 0xd219c32863)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 43 [44, 41, 35] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 80 [78, 72, 16] (by decide))⟩,⟨(up h 40 [38, 56, 8] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 90 [82, 122, 26] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ba2744a81d)) (.fork (leaf 0xba1342580d) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1d21e434867) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1722dc5a899)) (.fork (leaf 0xf616c2984b) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1021e434859) (leaf 0x14b68f28a))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x17a2b45582d)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xea0d419815) (leaf 0x1da3ac718cb)) (.fork (leaf 0xf61d439853) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1b633c6588b)) (.fork (leaf 0x1c61cc33863) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xf616c1d81b)) (.fork (leaf 0x10e18d) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x14227c4e821)) (.fork (leaf 0xe21442784d) (leaf 0x11d88a))) (.fork (.fork (leaf 0x820c417811) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0xfa1b43282d) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xc217c2781f) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x2402803004003004)) (.fork (leaf 0x2022043f879) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1762dc59893)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1ea3cc71873)) (.fork (leaf 0xf21d42a835) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1b6354698c3)) (.fork (leaf 0x390360680ca18822024) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xbe16c2784b)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 78 [74, 110, 14] (by decide))⟩,⟨(up h 38 [37, 46, 6] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 45 [41, 37, 61] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 86 [85, 94, 22] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 58] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 80 [79, 78, 16] (by decide))⟩,⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 89 [91, 93, 73] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1be27c4b88f)) (.fork (leaf 0x19e1bc2884f) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1d61ec3584b) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1762cc5583b)) (.fork (leaf 0xba16c2681d) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x2023c470881)) (.fork (leaf 0xf61cc2d83b) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1822c456831)) (.fork (leaf 0xee1642b817) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1da3ac728ad)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1de37c6784f)) (.fork (leaf 0xea1a432825) (leaf 0x106e06262))) (.fork (.fork (leaf 0xca13422843) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1aa2644a893) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x16a2b4548a5)) (.fork (leaf 0xb615429843) (leaf 0xc658523e))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x2023846e8a1)) (.fork (leaf 0xfe1bc3382f) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1aa324628c3)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x15226444809) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0x1b21e42c857) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1fa3d4798b5)) (.fork (leaf 0xee1cc33837) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1ea3746a8c5)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x11161b434))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1be33c4f88f)) (.fork (leaf 0x17627c4d893) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 79 [75, 71, 111] (by decide))⟩,⟨(up h 39 [40, 55, 103] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 88 [86, 96, 24] (by decide))⟩,⟨(up h 43 [44, 59, 11] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 82 [84, 86, 90] (by decide))⟩,⟨(up h 41 [42, 45, 33] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 91 [95, 83, 123] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ba2844e88d)) (.fork (leaf 0xba1442684b) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xe21a433829) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x1b617c2d853) (leaf 0x128820))) (.fork (.fork (leaf 0x105139) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1021e43b839) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1d62b45588b)) (.fork (leaf 0xe616c29813) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xea0f41a833) (leaf 0x1ca38c62865)) (.fork (leaf 0x1021c434831) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1b232462889)) (.fork (leaf 0xd619c31843) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x10b13f) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x15a2744888d) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x14227c4e899)) (.fork (leaf 0x3383705e0a013c25046) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xe21b43284d) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xc217c2d84f) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x73066)) (.fork (leaf 0x1021fc3b83f) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1762d459833)) (.fork (leaf 0x1ae15c23817) (leaf 0x12589a))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x2023c4768b1)) (.fork (leaf 0x1ea1d439865) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1ca19422825) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xee19c2b847)) (.fork (leaf 0x1ae27c4c897) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 78 [80, 70, 110] (by decide))⟩,⟨(up h 38 [37, 40, 46] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(bitC h 27 0 2 (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 85 [86, 69, 117] (by decide))⟩,⟨(up h 41 [45, 57, 9] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 58] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 80 [79, 78, 76] (by decide))⟩,⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 89 [90, 93, 25] (by decide))⟩,⟨(up h 43 [35, 11, 107] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1be2844f88f)) (.fork (leaf 0xbe14427847) (leaf 0x11a804))) (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1101d9)) (.fork (leaf 0x1d61bc3582b) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x17a2ec4d83b)) (.fork (leaf 0xba16c2a84d) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0xfe1ec3583b) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x3b05e0b015a2a85202c)) (.fork (leaf 0xee17c2c857) (leaf 0x123816))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1e61cc29833) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1be33c6388f)) (.fork (leaf 0xda1a432845) (leaf 0x105603262))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xde1ac1782b)) (.fork (leaf 0x14224446889) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ca2a4528a3)) (.fork (leaf 0xae15429843) (leaf 0xc4581300))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1be35c6789f)) (.fork (leaf 0xde1ac3382f) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x2023045e8a1)) (.fork (leaf 0xfe17c2781f) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x7a0b40e80d)) (.fork (leaf 0x18628c41803) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x17e2e45b897)) (.fork (leaf 0x1b21842c857) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1f23d4798d5)) (.fork (leaf 0xf21dc2b837) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1e636c69893)) (.fork (leaf 0xee19c31827) (leaf 0x110619430))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x2023e440879)) (.fork (leaf 0x1762744d88b) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 79 [80, 71, 111] (by decide))⟩,⟨(up h 39 [40, 35, 47] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 7] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨(up h 43 [44, 47, 59] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 82 [81, 84, 114] (by decide))⟩,⟨(up h 41 [42, 43, 33] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 91 [92, 95, 75] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3705e09d1342504601c)) (.fork (leaf 0xda1442680d) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0xde0c41782b) (leaf 0x1b235c6a899)) (.fork (leaf 0x1d21a432829) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1822e45b839)) (.fork (leaf 0xf616c2581b) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1101f7)) (.fork (leaf 0xfa1ec3985b) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1da2c45682d)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0x122814))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1d638c658ab)) (.fork (leaf 0x1e61ec3b873) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1d636c6588b)) (.fork (leaf 0xda19431825) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xda19416825)) (.fork (leaf 0x19e27c4780f) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x14227c48821)) (.fork (leaf 0xe214426849) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1da1b42682d) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1822fc5d89f)) (.fork (leaf 0xfe17c2d84f) (leaf 0x12d82a))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x11620c05803)) (.fork (leaf 0x2022043c871) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1e62ec598a3)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1e638c69873)) (.fork (leaf 0xea1942a835) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1e6354698c3)) (.fork (leaf 0xde1a433863) (leaf 0x10de14266))) (.fork (.fork (leaf 0xd212423809) (leaf 0xbe16c2b853)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨(up h 38 [40, 54, 6] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 23 [24, 21, 55] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 45 [37, 61, 13] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(bitC h 58 1 1 (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 86 [88, 118, 22] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 80 [79, 72, 16] (by decide))⟩,⟨(up h 40 [38, 36, 56] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 89 [93, 81, 121] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1be2fc4f81f)) (.fork (leaf 0x19e1bc2784b) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xe21b43584d) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1822f45d8b5)) (.fork (leaf 0xc21742a81d) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x87)) (.fork (leaf 0x1021f43a86d) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x10e1b1)) (.fork (leaf 0xee17c2b853) (leaf 0x124818))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1fe3bc758cf)) (.fork (leaf 0xf21d439865) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1ca1a432825) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1722d41c835)) (.fork (leaf 0x16a25449815) (leaf 0x1518f2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x34c3985b0ae15029c43026)) (.fork (leaf 0xe615429813) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1d6394718c3)) (.fork (leaf 0xfe1bc2782f) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x240280300400420700c010) (leaf 0x3883906a0cc19031442044)) (.fork (leaf 0xce19431823) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xba1540e815)) (.fork (leaf 0x13623445883) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ee2fc5b837)) (.fork (leaf 0x2b03603c0600b215024018) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1ea3cc6a875)) (.fork (leaf 0xfe1dc33837) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1ea35462855)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 79 [95, 111, 15] (by decide))⟩,⟨(up h 39 [37, 55, 103] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(bitC h 23 1 0 (by decide))⟩,⟨(up h 43 [41, 47, 59] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 83 [84, 87, 91, 67, 115, 19] (by decide))⟩,⟨(up h 41 [42, 57, 9] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [14, 12, 8, 32, 48, 80] (by decide)),(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 91 [95, 123, 27] (by decide))⟩,⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x63e)) (leaf 0x17a2744d81d)) (.fork (leaf 0xd616c25843) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1d21a433865) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0x1b61742d81b) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x106a0b) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1762b45588b)) (.fork (leaf 0xe615c29813) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x720d419815) (leaf 0x1e63ac71863)) (.fork (leaf 0x1021c436869) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ae33c638c3)) (.fork (leaf 0xe619431823) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0xee15c1b817)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x2f85009f1342584701e)) (.fork (leaf 0x3383705009e1282300e) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1c23746d89d)) (.fork (leaf 0xfa1b43582d) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x17a2ec5689d)) (.fork (leaf 0xfa1742681d) (leaf 0xf15db256))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x6704e)) (.fork (leaf 0x1021fc3d85f) (leaf 0x155ea4290))))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1762d459893)) (.fork (leaf 0x1ae17c2b817) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x2023c4778b1)) (.fork (leaf 0xea1cc32855) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e234467851)) (.fork (leaf 0x1ca1d432845) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xbe15c27847)) (.fork (leaf 0x16e2644b893) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(finish h)⟩,(up h 78 [77, 94, 14] (by decide))⟩,⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 85 [86, 93, 69] (by decide))⟩,⟨(up h 41 [43, 57, 9] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 43 [47, 11, 107] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x14227c4d897)) (.fork (leaf 0x3303605c0a013425044) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1b23544c859)) (.fork (leaf 0x1d61ec3786b) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1722d44c839)) (.fork (leaf 0xc21742d84d) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x110a1f)) (.fork (leaf 0xfe1ec3983b) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x3b05e0b015a2a84602c)) (.fork (leaf 0xb215c29817) (leaf 0xd259d338))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1e61cc31853) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x19e32c4784f)) (.fork (leaf 0x1ca19431825) (leaf 0x131832))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x620bc1682b)) (.fork (leaf 0x14224447889) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1c22844e821)) (.fork (leaf 0x1a214426811) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xfe1bc35867) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xfe17c2b81f) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x15222414809)) (.fork (leaf 0x14624c41803) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1722dc59897)) (.fork (leaf 0xc21642b849) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0xf21dc33857) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1e635c69893)) (.fork (leaf 0xee1bc33863) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xd216424809) (leaf 0xee1cc33863)) (.fork (leaf 0x1762744d893) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 79 [80, 77, 75] (by decide))⟩,⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨(up h 43 [44, 41, 11] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 80 [78, 112, 16] (by decide))⟩,⟨(up h 40 [38, 8, 104] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 91 [92, 89, 75] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ba2f44e81d)) (.fork (leaf 0xba14426845) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xf21a432829) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1722dc5a839)) (.fork (leaf 0x1b61ec2d853) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x14be9051e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1da2f4588ad)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0xced96242))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1e61d439863) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1d633c6584b)) (.fork (leaf 0xe61ac31823) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x14227c1081f)) (.fork (leaf 0x19e27c4888f) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1c22844f899)) (.fork (leaf 0x1a21442784d) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1da1b43284d) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x17a2b44e83d)) (.fork (leaf 0xfe17c2d857) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x2022043f841) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1e62dc598a3)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1ee3cc71873)) (.fork (leaf 0xfa1d432835) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1b635469893)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x10d613266))) (.fork (.fork (leaf 0xa212423809) (leaf 0xb215c2a853)) (.fork (leaf 0x16e27c4b817) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 78 [94, 110, 14] (by decide))⟩,⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 23 [24, 21, 31] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 86 [88, 94, 118] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 80 [79, 76, 112] (by decide))⟩,⟨(up h 40 [39, 38, 104] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 89 [91, 81, 121] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1be2fc4f88f)) (.fork (leaf 0xbe13c25847) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1762ac4d83b)) (.fork (leaf 0x1ba1742d81d) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x85)) (.fork (leaf 0x1021f43d875) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1e22c456831)) (.fork (leaf 0x1ae1642b817) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1da3ac5686d)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xd219422825) (leaf 0x10760740c))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1aa2744a893) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ca2d4568a5)) (.fork (leaf 0xb615429813) (leaf 0xc758723e))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1de1bc3384f) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ca354628c3)) (.fork (leaf 0xe619c32863) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xde13c1780f)) (.fork (leaf 0x1922a444809) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ee2fc5b897)) (.fork (leaf 0xc21642a849) (leaf 0x12789e))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1ea3cc728b5)) (.fork (leaf 0xee1cc2b837) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1ea3746a895)) (.fork (leaf 0x398370680ce18823026) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x17e2dc4f897)) (.fork (leaf 0x17627c4d88b) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 79 [71, 95, 111] (by decide))⟩,⟨(up h 39 [37, 35, 47] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 88 [86, 120, 24] (by decide))⟩,⟨(up h 43 [44, 11, 107] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 82 [86, 90, 114] (by decide))⟩,⟨(up h 41 [42, 45, 9] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 91 [95, 75, 123] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x13a2544681d)) (.fork (leaf 0x9a12c2280d) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ee3646b857)) (.fork (leaf 0xf21a433849) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1822e45b8b5)) (.fork (leaf 0x1b61ec2f85b) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1021e43a859) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1d62ec5588b)) (.fork (leaf 0x1aa1742c855) (leaf 0x121892))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1ea39462865)) (.fork (leaf 0x1e61dc3a873) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1d633c658c3)) (.fork (leaf 0xe619c31843) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x14d86a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1822844f89d)) (.fork (leaf 0xa213c26849) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1fa3746d89d)) (.fork (leaf 0xe21b42682d) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1822f45689d)) (.fork (leaf 0xc217c2b84f) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x2102202402803004)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1e62d459893)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1ee3d479873)) (.fork (leaf 0xf21d432855) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1338b6))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xba16c2684b)) (.fork (leaf 0x16e27c4b893) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 78 [74, 70, 14] (by decide))⟩,⟨(up h 38 [37, 34, 6] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 85 [93, 69, 117] (by decide))⟩,⟨(up h 42 [44, 46, 106] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 80 [79, 78, 96] (by decide))⟩,⟨(up h 40 [39, 38, 36] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 89 [90, 73, 121] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x13e26c4b88f)) (.fork (leaf 0xa213c2380f) (leaf 0xb4d62234))) (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1be36c6585b)) (.fork (leaf 0x1d61ac3184b) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x17e2ec5583b)) (.fork (leaf 0xba16c2a81d) (leaf 0x12a824))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0xf61cc3585b) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3b05e0b015a2a85208c)) (.fork (leaf 0xb215c23817) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1e23b4758ad)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1de33c6384f)) (.fork (leaf 0x1ca1b434865) (leaf 0x105e04406))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1622b41882d)) (.fork (leaf 0x1a626c49883) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ca2b4528a3)) (.fork (leaf 0xae15429813) (leaf 0x11f80e))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x2023846f8dd)) (.fork (leaf 0xde1ac2782f) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x19631461883)) (.fork (leaf 0x1021842c821) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x13a2340e80d)) (.fork (leaf 0x15224444809) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x17e2dc59837)) (.fork (leaf 0x1b21642b849) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1fa3d4798e5)) (.fork (leaf 0xfe1dc39857) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xee1bc33847) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x2023fc4087f)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 79 [77, 75, 71] (by decide))⟩,⟨(up h 39 [40, 35, 7] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨(up h 43 [44, 35, 11] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 82 [81, 86, 114] (by decide))⟩,⟨(up h 41 [42, 43, 9] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 91 [89, 95, 27] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3705e0a013a2684a01c)) (.fork (leaf 0x3303605c09a1282200c) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1c23646a899)) (.fork (leaf 0x1d61b435863) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1722dc54839)) (.fork (leaf 0x1b616c2581b) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x2023e47b8f5)) (.fork (leaf 0xfa1ec3585b) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1da2f45682d)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1d638c5586b)) (.fork (leaf 0xf61cc31853) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1a233c6588f)) (.fork (leaf 0xea19431845) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xa611421803) (leaf 0xea1941a825)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1c22844f821)) (.fork (leaf 0xc214426811) (leaf 0x11e80c))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xe21bc3582f) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xfe17c2d81f) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x14620c11803)) (.fork (leaf 0x20220438841) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ea2f45c8b5)) (.fork (leaf 0xb215c2a849) (leaf 0x12681c))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1ea1d432835) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1b635c698c3)) (.fork (leaf 0xde1a433847) (leaf 0x10e615266))) (.fork (.fork (leaf 0xb212422809) (leaf 0xf61cc2d853)) (.fork (leaf 0x13e2744d88b) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 86 [94, 118, 22] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 80 [79, 112, 16] (by decide))⟩,⟨(up h 40 [38, 48, 8] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 90 [92, 94, 122] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340680b) (leaf 0x3785f0a013e2584701e)) (.fork (leaf 0x19e1bc2f84f) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xfa1b435865) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xfa1742a84d) (leaf 0x12b826))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x4f01e)) (.fork (leaf 0x1021f43685d) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x16e2d4598a3)) (.fork (leaf 0xee15c29817) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x10d1ef)) (.fork (leaf 0xf21d439835) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1ca1d436865) (leaf 0x10960b414))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x20230440841)) (.fork (leaf 0x1aa2744c895) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1622a453889)) (.fork (leaf 0xe616c2b853) (leaf 0x120810))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1e6394718c3)) (.fork (leaf 0x10c16f) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x106121) (leaf 0x10f1c5)) (.fork (leaf 0xe61ac32863) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xea1541a815)) (.fork (leaf 0x19623445883) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1ee2dc53837)) (.fork (leaf 0x1b617c2e85b) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1f23d4728b5)) (.fork (leaf 0xee19c2b837) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xe21a433865) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1b627c4d81b) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 38, 70] (by decide)),(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨(up h 39 [47, 55, 103] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 43 [41, 59, 11] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 84 [83, 88, 68] (by decide))⟩,⟨(up h 41 [43, 45, 57] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 2 (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 91 [83, 123, 27] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x2bf)) (leaf 0x1422744d895)) (.fork (leaf 0xd613c2580b) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xd219c32829) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0x1b61ec2e85b) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1d62b4558a3)) (.fork (leaf 0xe615c29843) (leaf 0xca58d240))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1021c437831) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ae33c648c7)) (.fork (leaf 0xe619431843) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x13e25c0f817)) (.fork (leaf 0x19623c45883) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3785009f1342584701e)) (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xba56d236))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1c23746d8d5)) (.fork (leaf 0xfa1b43584d) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x17a2ec5a83d)) (.fork (leaf 0xfa1742a81d) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x5b036)) (.fork (leaf 0x1021fc3d86f) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1762d4598a3)) (.fork (leaf 0x1ae17c2b847) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x2023c4778d1)) (.fork (leaf 0xfa1d439835) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1c234467851)) (.fork (leaf 0x1ca1b432825) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xea1942a845)) (.fork (leaf 0x1aa2d44a815) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(start h 7 (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 22 [18, 6, 86] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 85 [86, 81, 117] (by decide))⟩,⟨(up h 41 [43, 33, 57] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 43 [47, 35, 107] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3705e0a013a2684a08c)) (.fork (leaf 0x3302e05009a1282200c) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1f23646a859)) (.fork (leaf 0x1d61bc35863) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1722d454839)) (.fork (leaf 0xc21742d855) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x10ea1b)) (.fork (leaf 0xfe1ec3985b) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3b05e0ad1542904602c)) (.fork (leaf 0xee1642b853) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1e61ec39833) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1be3446788f)) (.fork (leaf 0xca18c22825) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xee19c1b827)) (.fork (leaf 0x12223c46889) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1822844e821)) (.fork (leaf 0x1a21c42884d) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1be36c6789f)) (.fork (leaf 0xe21bc2782f) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x1be17c2b84f) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1322240c809)) (.fork (leaf 0x18622c41803) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0x1b21642b855) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0xf21dc39837) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1e635c698c3)) (.fork (leaf 0xd219c23827) (leaf 0x1348b8))) (.fork (.fork (leaf 0xd214424809) (leaf 0xea1cc32863)) (.fork (leaf 0x13e2744d81b) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩,⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 43 [44, 41, 59] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 80 [78, 96, 16] (by decide))⟩,⟨(up h 40 [38, 56, 104] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ba2744681d)) (.fork (leaf 0xda1342580d) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x620bc15827) (leaf 0x1c23646b8d5)) (.fork (leaf 0xf21a432849) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1f22e45b8b5)) (.fork (leaf 0x1b616c2984b) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1021e42c839) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x15a2ac4682d)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xce595242))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1de3ac718cb)) (.fork (leaf 0x1e61ec3a873) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1d633c6588b)) (.fork (leaf 0xe61ac31843) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1422741081d)) (.fork (leaf 0x10f18d) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1822844f899)) (.fork (leaf 0xa213c26811) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1141dd)) (.fork (leaf 0xda1942682d) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1fa2f45689d)) (.fork (leaf 0xbe16c2b84f) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x640a813024043084)) (.fork (leaf 0x2022043f861) (leaf 0x1596ab292))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1ee3cc718d3)) (.fork (leaf 0xfa1d432855) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1a233c2884f)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 78 [70, 110, 14] (by decide))⟩,⟨(up h 38 [37, 54, 6] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 86 [85, 70, 22] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 80 [79, 76, 96] (by decide))⟩,⟨(up h 40 [39, 38, 8] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(bitC h 45 1 3 (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 89 [91, 93, 121] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x17e27c4b81f)) (.fork (leaf 0x19e1442780f) (leaf 0xb6565234))) (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1d61ac2582b) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1762cc4d83b)) (.fork (leaf 0xfa1742d81d) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x5)) (.fork (leaf 0xf61ac2d83b) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1622b448831)) (.fork (leaf 0x1ae1dc2c857) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1de33c4784f)) (.fork (leaf 0x1ca1d434865) (leaf 0x107607262))) (.fork (.fork (leaf 0xca15422843) (leaf 0xea1cc1a833)) (.fork (leaf 0x16a2744a893) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ca2b4548a5)) (.fork (leaf 0xe616c2a853) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x2023846c8a1)) (.fork (leaf 0xde19c2782f) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ca324628c3)) (.fork (leaf 0xd619c32863) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xbe13c0f80f)) (.fork (leaf 0x19226444809) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x17e2dc53837)) (.fork (leaf 0x1b21642b819) (leaf 0x12781e))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ee1dc39867) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1ba35462895)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1ba3544e895)) (.fork (leaf 0x1b627c4d893) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 79 [75, 95, 15] (by decide))⟩,⟨(up h 39 [40, 7, 103] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 88 [86, 72, 24] (by decide))⟩,⟨(up h 43 [44, 59, 107] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 82 [84, 86, 114] (by decide))⟩,⟨(up h 41 [42, 45, 57] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 91 [95, 83, 27] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1422744681d)) (.fork (leaf 0xda1442684b) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ee3646b897)) (.fork (leaf 0x1d21c434867) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x1b617c2d84b) (leaf 0x1288a0))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1021e43a869) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1d62ec558a3)) (.fork (leaf 0x1a61cc2d853) (leaf 0x121812))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1ca38c52865)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1b633c658c3)) (.fork (leaf 0xd619c31823) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x10ca17) (leaf 0x13a26c0e81b)) (.fork (leaf 0x15a2744680d) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x14227c4e891)) (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xe21b43282d) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1822f45a8ad)) (.fork (leaf 0xc217c2d81f) (leaf 0x12c828))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x79072)) (.fork (leaf 0x1021fc3783f) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1e62d4598a3)) (.fork (leaf 0x1ae1dc2b817) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1ee3d4798e3)) (.fork (leaf 0xea1cc2a835) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ae354698c3)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x133836))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xa213c2684b)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 78 [80, 70, 14] (by decide))⟩,⟨(up h 38 [37, 40, 54] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 85 [81, 93, 117] (by decide))⟩,⟨(up h 41 [45, 57, 105] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 80 [79, 78, 72] (by decide))⟩,⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 43 [59, 11, 107] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x17e2844f81f)) (.fork (leaf 0xde14427847) (leaf 0xb4561234))) (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1be36c6985b)) (.fork (leaf 0x1d61ec35863) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x17e2ec5983b)) (.fork (leaf 0xfa1742d855) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x2023fc778bf)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x14f69752c))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x2f0580ad1542904602c)) (.fork (leaf 0xbe1642b817) (leaf 0x123896))) (.fork (.fork (leaf 0xea0f41a825) (leaf 0x1e23b4758e5)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1de33c6388f)) (.fork (leaf 0xda1a432825) (leaf 0x105e04262))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xf61ac1d82b)) (.fork (leaf 0x16224446889) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x16a2b4528a3)) (.fork (leaf 0xe615c2a853) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1be33c4f85f)) (.fork (leaf 0xfe1bc3582f) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1021842f859) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xba1340e80d)) (.fork (leaf 0x13224444809) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ee2fc5c8b7)) (.fork (leaf 0xf21642b849) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1f23d4798b5)) (.fork (leaf 0xfe1dc39867) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1e636c69853)) (.fork (leaf 0xce18c23827) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x2023f44087d)) (.fork (leaf 0x1b62744d88b) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 79 [80, 95, 15] (by decide))⟩,⟨(up h 39 [40, 35, 55] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨(up h 43 [44, 47, 11] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 58] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 82 [81, 86, 90] (by decide))⟩,⟨(up h 41 [42, 43, 57] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 91 [92, 95, 123] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3705e0a013a2684601c)) (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1b235c6a859)) (.fork (leaf 0x1d61bc3686b) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1f22e45b8a9)) (.fork (leaf 0x1b61ec2d84b) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x112a23)) (.fork (leaf 0xfa1ec3983b) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1da2b45288d)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0x122894))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1d638c6586b)) (.fork (leaf 0x1e61dc39863) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1d636c6584b)) (.fork (leaf 0x1ca1b432863) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x9611421803) (leaf 0x15a29416825)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1822844f821)) (.fork (leaf 0x1a214426849) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1c237c6b89f)) (.fork (leaf 0xe21bc3584f) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1822fc5b89f)) (.fork (leaf 0xbe16c2781f) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x12620c09803)) (.fork (leaf 0x2022043c841) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1e62ec59893)) (.fork (leaf 0xc21642b855) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1ea1d432855) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1e635469893)) (.fork (leaf 0xee1bc34867) (leaf 0x10de14426))) (.fork (.fork (leaf 0xa212422809) (leaf 0xee1cc2b853)) (.fork (leaf 0x13e2744d893) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 86 [82, 70, 118] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 80 [79, 96, 16] (by decide))⟩,⟨(up h 40 [38, 36, 104] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3785f09f1342584701e)) (.fork (leaf 0xbe13c2380f) (leaf 0xb8569236))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xe21b43582d) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1822f45d8ad)) (.fork (leaf 0xc21742681d) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x4e01c)) (.fork (leaf 0x1021f43a83d) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1762dc5a8b3)) (.fork (leaf 0x1ae15c29847) (leaf 0x124898))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0xf21d439855) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xea1b432825) (leaf 0x10960b264))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1722dc1c837)) (.fork (leaf 0x16a2744c895) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1111a7)) (.fork (leaf 0xb615c29843) (leaf 0xc8589310))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1d6394718a3)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x388390660c818a30842044)) (.fork (leaf 0x1c619c32863) (leaf 0x12f82e))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x13a2540e815)) (.fork (leaf 0x15623445883) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x16e29c4b837)) (.fork (leaf 0x105159) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1ea3cc5a875)) (.fork (leaf 0xfe1dc2b837) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1ea3544a855)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x14227c4e89b)) (.fork (leaf 0x17627c4d81b) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨(up h 39 [35, 47, 7] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 43 [41, 35, 107] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 50 [54, 58, 18] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(bitC h 18 1 2 (by decide))⟩,⟨(up h 41 [43, 45, 33] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 91 [83, 75, 27] (by decide))⟩,⟨(bitC h 43 0 2 (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ba2844e895)) (.fork (leaf 0xd616c2580b) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xe21a433849) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xf617c2d853) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1021e43b859) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1d62ec568ab)) (.fork (leaf 0xe616c29843) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x7a0d419825) (leaf 0x1da39471865)) (.fork (leaf 0x1021c434851) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1a232462889)) (.fork (leaf 0xe61ac33863) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x10613f) (leaf 0x4207c0e81b)) (.fork (leaf 0x15a2744688b) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x3785f0a013e2684b08e)) (.fork (leaf 0x3382f05009e1282300e) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xda1ac2682d) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xc217c2d857) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x6a054)) (.fork (leaf 0x1021fc3b85f) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0x1ae1dc2b847) (leaf 0x12581a))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x2023c4768d1)) (.fork (leaf 0xea1cc32835) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1a233c48851)) (.fork (leaf 0x1ca1d432825) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xde19c27847)) (.fork (leaf 0x16e27c4c897) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 78 [80, 74, 110] (by decide))⟩,⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 45 [47, 41, 61] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 85 [86, 93, 117] (by decide))⟩,⟨(up h 41 [45, 33, 57] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 18] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩,⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 43 [35, 59, 107] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x17e2844f88f)) (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0x1d61bc3584b) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x17a2ec5983b)) (.fork (leaf 0xc21742d81d) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x2023f46e8bd)) (.fork (leaf 0xfe1ec3585b) (leaf 0x14ee9628c))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x3b0580ad1542904602c)) (.fork (leaf 0xbe1642b847) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1e61cc31833) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1de37c678c7)) (.fork (leaf 0xea1b434865) (leaf 0x1318b2))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x7e0ec1782b)) (.fork (leaf 0x16224447889) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x388590aa14c29051822)) (.fork (leaf 0xb615c2a853) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xde1ac3384f) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x2023045f8b1)) (.fork (leaf 0x1be17c2b81f) (leaf 0x12e82c))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x19222424809)) (.fork (leaf 0x18624c41803) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x17e2e45b8a7)) (.fork (leaf 0xc21642b819) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1f23d4798e5)) (.fork (leaf 0xf21dc33837) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1e636c698c3)) (.fork (leaf 0xde19c31847) (leaf 0x110619268))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x2023c440871)) (.fork (leaf 0x1b62744d893) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 79 [80, 71, 95] (by decide))⟩,⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 31] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨(up h 43 [44, 47, 35] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 103 [99, 111, 119] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨(up h 41 [42, 43, 45] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 91 [92, 95, 83] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3705e0a013a2504601c)) (.fork (leaf 0xba1442680d) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1d21a432849) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1822e45b8a9)) (.fork (leaf 0x1b616c2981b) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0xfa1ec3986b) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1da2c45688d)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0xcf597242))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1e61d439853) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1d636c658c3)) (.fork (leaf 0xea1b432863) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x10210418821) (leaf 0x7a0d416825)) (.fork (leaf 0x19e27c4788b) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0880f) (leaf 0x14227c4c821)) (.fork (leaf 0xc214426849) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xfa1b42682d) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xbe16c2b81f) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x2022043e879) (leaf 0x159eac556))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1e62dc59893)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ee3cc69873)) (.fork (leaf 0xfa1d42a835) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1b635469853)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x10d613424))) (.fork (.fork (leaf 0xb212423809) (leaf 0xea1cc2a853)) (.fork (leaf 0x1b22844c889) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 86 [88, 70, 118] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 71] (by decide)),(up h 80 [79, 76, 16] (by decide))⟩,⟨(up h 40 [38, 36, 48] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 89 [91, 73, 121] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1be27c4781f)) (.fork (leaf 0xde13c25847) (leaf 0x11b806))) (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xe21b435865) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xc21742a84d) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x7)) (.fork (leaf 0x1021f43d86d) (leaf 0x15269d28e))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3603c0600b115c2a048030)) (.fork (leaf 0xbe15c29847) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1ca1a432845) (leaf 0x1328b4))) (.fork (.fork (leaf 0xca13424845) (leaf 0xf61cc1d833)) (.fork (leaf 0x1aa2d44a893) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x16e2a4538a3)) (.fork (leaf 0xe615429843) (leaf 0xc758730c))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1de1bc3382f) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ca354648c5)) (.fork (leaf 0xce19431843) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x7a0d40e815)) (.fork (leaf 0x11e23445883) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x17e2dc4b837)) (.fork (leaf 0xf21642a849) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0xfe1dc33857) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1ea3746a855)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x1358ba))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1be35c4f897)) (.fork (leaf 0x1b627c4d88b) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 79 [71, 111, 15] (by decide))⟩,⟨(up h 39 [37, 35, 55] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 88 [87, 84, 96, 72, 120, 24] (by decide))⟩,⟨(up h 43 [41, 47, 35] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 83 [84, 81, 91] (by decide))⟩,⟨(up h 41 [42, 33, 57] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 91 [95, 75, 27] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x17a2744a81d)) (.fork (leaf 0xda1742684b) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ee37c6b897)) (.fork (leaf 0xf21a433829) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x1b617c2d81b) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1021e43a839) (leaf 0x14585a))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x17a2c4568ab)) (.fork (leaf 0xea1642a815) (leaf 0xcd593242))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xf61d439863) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1d636c678cb)) (.fork (leaf 0xe619c31823) (leaf 0x130830))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1c22844f89d)) (.fork (leaf 0xc21442784d) (leaf 0x11d80a))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1ba3544e85d)) (.fork (leaf 0xfa1b43284d) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x17a2d45689d)) (.fork (leaf 0xc217c2b81f) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x610a212422843084)) (.fork (leaf 0x2022043f87d) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1762dc598a3)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1ea3cc718b3)) (.fork (leaf 0xf21d432835) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ae35469893)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x10c611266))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xda1ac2684b)) (.fork (leaf 0x1ae27c4b893) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 78 [74, 94, 14] (by decide))⟩,⟨(up h 38 [37, 46, 54] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 21] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 86 [85, 88, 94] (by decide))⟩,⟨(up h 42 [44, 58, 10] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 80 [79, 78, 112] (by decide))⟩,⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 89 [91, 93, 81] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x17e27c4b88f)) (.fork (leaf 0x19e17c2884f) (leaf 0xb5563234))) (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1b634c6585b)) (.fork (leaf 0x1d61ac3182b) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xfa1742d84d) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x2023f47c881)) (.fork (leaf 0xf61cc3583b) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1622b454831)) (.fork (leaf 0x1ae1642b847) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xea0f41a815) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1de37c6788f)) (.fork (leaf 0xea1a432845) (leaf 0x106605262))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x720dc1a833)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ca2d4528a3)) (.fork (leaf 0x1a615c2a853) (leaf 0x11f88e))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x2023846e8d1)) (.fork (leaf 0xfe1bc3384f) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x10218428821) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xda1341680d)) (.fork (leaf 0x19224444809) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x16e2cc4b837)) (.fork (leaf 0xf21642b819) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1fa3d4798d5)) (.fork (leaf 0xee1cc33857) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x11161b268))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1b62744d81b) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 79 [75, 71, 95] (by decide))⟩,⟨(up h 39 [40, 47, 103] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 128 [126, 124, 64] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 88 [86, 84, 24] (by decide))⟩,⟨(up h 43 [44, 35, 107] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 58] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 82 [81, 90, 114] (by decide))⟩,⟨(up h 41 [42, 43, 105] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 91 [89, 75, 27] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3705009d1342504601c)) (.fork (leaf 0x3303605c0a01342500c) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0xde0c417827) (leaf 0x1c23646a859)) (.fork (leaf 0x1d61ec3686b) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1722dc4c839)) (.fork (leaf 0x1b61ec2d81b) (leaf 0x129822))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x2023e47b8d9)) (.fork (leaf 0xfa1ec3583b) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1da2b44682d)) (.fork (leaf 0xbe1642b853) (leaf 0xd159b244))) (.fork (.fork (leaf 0x720d412815) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1e61ec39863) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1de344678c7)) (.fork (leaf 0xea19431825) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x7e0dc17827)) (.fork (leaf 0x10d18f) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1422744c821)) (.fork (leaf 0x1a21842884d) (leaf 0x11e88c))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1be36c6b89f)) (.fork (leaf 0xe21bc3384f) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xfe17c2b84f) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x18620c21803)) (.fork (leaf 0x12622c41803) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ea2e45a895)) (.fork (leaf 0xf21642b855) (leaf 0x12689c))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0xf21dc39867) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xde1a433827) (leaf 0x10e615428))) (.fork (.fork (leaf 0xd212422809) (leaf 0x20238440861)) (.fork (leaf 0x17627c4e89b) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 86 [70, 118, 22] (by decide))⟩,⟨(up h 43 [44, 41, 47] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 80 [78, 76, 16] (by decide))⟩,⟨(up h 40 [38, 48, 104] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 90 [92, 74, 122] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3785f0a013e2684701e)) (.fork (leaf 0x3383705e09e1282300e) (leaf 0xb956b236))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xda1ac3284d) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xba1542681d) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x5602c)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x16e2d459893)) (.fork (leaf 0x1ae1dc2b853) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1121ef)) (.fork (leaf 0xfa1d439865) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xda19422825) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xae12423843) (leaf 0xba15426845)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1622a452889)) (.fork (leaf 0xb615c29813) (leaf 0x120890))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1e6394718a3)) (.fork (leaf 0x1021c43786d) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1131c5)) (.fork (leaf 0xd619431843) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x7e0dc0f817)) (.fork (leaf 0x13623c45883) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1ee2dc4b837)) (.fork (leaf 0x1b61742d853) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1ee1dc33857) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xf21a433865) (leaf 0x11462126a))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1b62ec4d893) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 43 [41, 59, 107] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 84 [82, 88, 68] (by decide))⟩,⟨(up h 41 [43, 45, 9] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(bitC h 33 1 3 (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 91 [75, 123, 27] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xafc5bb82c285a3073411342cf96920f1c30082cd8bf22e842f9428d88d60a32165ca5714c22d5a163c8b1116a2d5a13dc9e904f50ae63f389e9146d0ade7e18fc515f10ad648d891716ad0ace2218b44856336546d542af9bc20bb46f142ad94c62902155cbf1108908565a0823d17420852154c86d10cd0a8e7d681371f5d0a161b78284853b3be42718efa8183030459e429b9d9a3b8214ccf41026a3d0a14bcfcf052d04e609c8fd8852f04e47eb429394d6158c5a24291910e2a92147c7db0f5d0a3636286ae85173dfc3028f8082733f4c09c8fd48513236c46c8116850f235c46a8116850b09dc19a423d847a2d02141c7e114c628e213fcb07161a2d5a13ec5f5179217da13dc9e7022d09962238b4484bb234c5a5425b82721c52128c6af169509361f783e90229092e2e685d50106180408c41fb87f207ea123c1b10bdd090e5a588cb047f2bdc56e42378696025c0924233825e21ac44188668457097c19f4227867e2edc19c421f89c2137408c4215846e2d02105c94b12a22d5a101c0a306960492100c5750d6d07f650a81fc83ff291c5218b5683fb286408d41fb87e604520fcc6ab03ef1214241811483eb2d0c1708ba305b907ce2268453023107c67fa900482bb057472141ef82ba39020f4c15d1c7d07760ae8e3c83a7057471d413d827a355a0e7c13d1aa9071e09e8d52838b04f46a841c3827a353a0a5c14b1a9107060a58d46837f052c6a241bd8296350a0ddc14b1a8105360a68d2a8373053469441b7829a349a0dac14d1a4906ce0a68d228343002c68d419f82aa330a0c6c155198106260aa8cbe830b055465e418381ca32820a7c14f192106060a78c8e82a30544641415982a232020a2cc7302b20514632417f82b231820bcca37181a28ea0b3c7f9126d0596023812082c711fc08a4161968a199c0afc3cf087d01de03b811482bb38dc0008e3882af08cc5a0415395022a0c08b4031883a00c421240c18faa03045a1414d9a3e04bc690414b9a7a34fc0a3cb4103662d220a1cd2d173634ba0a0cd591ab604fe0f38b40827b352c0998d4c81e3342c6848b9319bd002e0058d0519e5002e0ae80f102aa33140a48cb702a6329c0a78c97028204fc0a18147029604f400590032002309a005c00b186904f609e8c428297052c6264147828e316a0a1c14318d504fe09f8c7a8283053464440f182aa0524072814f02a2336466d8cc9198632cc65a8cab194632446418157028a05046318c6518be314c0788c5082af31cc637815682bb05540a480e519de33c466f815b19aa330c65a8ca119322dec64d415b99be331c5c58cc882b30564627811d18a105660a08c5282af20b459e4155997204c465d414981ca054c65240e582aa055c0a48145028231d463b8c6f18c6319462f8c5301ca31420abc151190905560a78c9282a7054c0a8814d190d054e0a78c9482a331f40018c7e829f322c0968c8c829b04fc0a48c78827f050c09f8c688287051c0a18c58828f052c0a38c4a8297052c0a690011ffe30920a6c00b1865052e09e8c40829304fc0a28c66827f050c09f8c568287051c0a18c48828f051c0a48fff1ffa308a0a4c00b1861051e09e8c3e828b04fc0a08c54827f050c09f8c468287050c0a28ffd1ff630820a2c00b185d050e09e8c3c828304fc622814102863fe47fb8c1c8287002c6154141827a30e209fc13f02823fec7fc8c1e8283002c616413f987604f659b8c3680172ccc614400980122fb4005413b80122fac005413980122fa4005413780122f9c005413580122f7c005400780122ef40054005800a2d9c0034133800a2d940034131800a2d8c0034003800a2d84003400180022d7c001412f80022d74001412d80022d6c001411d80022d64001411b96722cd45a94119966e2ccc5a84117966a2ce45a7411596662cdc5a640fd80162cc400440fb964e002a07ccac5001503de538800a81eb29b400540f392d2002a078c779000503963bb800281c7001c3b9800481c3001c3b8800481bf001c3b6800481bb001c3b5800481b7000c3b3800081b3000c3b2800081af000c3b1800081ab000c3b0800081a7000c3af800081a31d2400440cf8e8a0022066c7430011032e39c800881931cdc00440c78e260022062c7090011030e3438008817f15b400440bd87ca001205cc3e3000902de1f0800481670f7c00240b187ba0012056c3db000902ae1ec800481530f5400240a787a60012050c3a70001027e1d28000812b0e74000408d872a0022045c38d001102260e38004810f0714002408583860012041c1c1000902060df800480ff06f4002407d8376001203dc1b9000901e60da800480ef0614000407582fe0002039c0d9000901c606b800480df0354002406d81a60012035c0d1000901a6067800480cf0334002406581960012030c0c90009017e063800480b7022c0004059810e000202bc0830001014e03f800080a301ec000404b80ee0012024c075000900f60398004806301c4002402f80da0012016c06b000900ae03480048053019c002402780620002012c0290001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0xd841b28e4906aa39621b2c3651ccd0d861b08e7482bb38640ae41bd9c2e06f20dace1503690da6708818483a7123c0e983691c1e0e3470f436986d238b2247cdf9091b3794245cdcf091336e4243cda908f3364c0e1cd7f037705046b541b39a1e05fa0a0c35d0282070c0dd8d311a1a06ca0a0c1411ab90d7667b8359999633820accc5f02b107c662e8158833f07c40cf83591fd5067e0cf8ff283e307c41ae83591fd10d760cf8ff085470a8c7d5835d1f410a8e1518fb486d70dac7d4835d1f3d0dae1518fb286af0d5c7d3835d1f390d5e1518fb0869b0d341af8f3e869b0a647a641ef83de0d7c79e41ef85323d2a0f4c1e906be3ce20f4c2991e8d07760ee81e906aa39820f4c3651cdd07761b08e7c838f071c0ee83551cbd07761b28e6c838f0d8473d41c5838a071c1aa8e5c838f0d9473541c586c239e20dfc1bf038a0d5472d41c586ca39a20dfc3611ced05760ae81bf071a389a0dfc3691c6906f60f781bd071a38920dec3691c6506d60f481b5071a388a0dac3691c6106160ee8185071a38820c2c3691c5d06060c081c702a234d40df4181828235820bfc17f038a06f40da8d3282ff05046af4159830a0d341ab818102b205fc1b543239e4a3c8c525429385262cf20fcc18d01f6045c3cb832283c32d2c37781f8830f04bc0f081ab030d11de0968097011d11d65a486ef0711064609785790322061a190c12d0fb60c82146cb4b08d61b141468bb70d6911ce08e8322855304bc1544471825a02ec0474305825a0c12177cb43034a0bba1d4c001076215dc1d4446f826a287453a4467825e077c0d6818680130024596428f825a0a3a115c34b04551166036805f09a11156030807109a1112651b8c01147d111e19b8ba7067507260998603034e09040cb81c8888b2d2c35a8bb70d5d110e3598b4a88831aac5a5443f8bde2d2221ec905168510ee4818b42887300044b7413b82761cfa21bc1310fb110d600083a8886726ec5a24431825e061a217c12d011d00ce08e8032847308e45a043e7800a0f9a216c5f1169110ae2fc8b48885317dc5a444278bea2d2220bc133039104de09b868a846b08d45a0420f841e2cfa104c209167d08161028b3e841b083459f4415825e219a16dc2db16850b6616c8b428733001c1cc42df85be2d0a208c4411689103e4538b3e8817228459f440988922d12201c43f16890ff65708b4a87cb2b6c5a543e395c62d2a1f0cadf16950f7e56e8b4a87bb1ab45a543db90822cf21ecc12d0f5d0f5e4228b3c87ab20ec59e43d3907a2cf20dbc0090e990626303860d16a905460db81891a2634540788b3d19e633e46718151077f331c3fe8cc8831306246794207840e2cfa1dcca490fda05e21d6cb490dfa2d240d88148874f087c24e43a58b0204521d1c0090e521d321d0c04902310dae1b58c708313062467e42b7856e3f221cfc2b71f8d0d5e1ab8c9c869b0d34656404b8086012c20f439d85822e74162439b8cde197c5aa4397858a2e7416043959d52115475543939bc224546f143919df2286c77d438f9bc224646f140ad883a02b420f438d9c3a060c70d438b9bde37c46f08de31baa2eec6e64389879e17e21c3c1b10bed0e162128b6b0841059629880ef02c90e0e5a186fd016a0b5a1c0cb4305be0b5c2fb806501ed0df63cc8b3c86f72ac4192423b84762d021bcc1ad16810dd60ff8a3a86e70edc30085d086e304a45b5812486db1bf416b41a18cda074431a418d9106222408b418386e62d0c4b28b3c82b70d3c19b41558fa620ea0a6c4451689052e2f98b48829319cc1894143823a1e1209ec9d513a2045a072ca39182228d2005c14306da04f40a5814f1a7605340c68183001603940a481551a3634740ad81a1198e342464c81028343328465a81a11992342c6558825167906866618cb11982335c6758cf31a01060e0c18cd1034203c4673418d834203c40c68ceb1a06002c68e436d828235920a1cd791aee0db46b381431ad10db60a78d370382073c0dcc1411ac5053e0dc836d0312340c0a7818d19d90db668c818919fa33ca0c4c14f19d2339c0ad8151828a33320a7c1450306334a0a2c18906da0dc40a7815106d605121b8c357193d0db61a68cae86d70dac59e8c6d0f3231ba1b5cb45168231bc0318c6c86d338a40038e2a86cb398c0028e6486c339c44cd8e7286bf2cf479982931e690d767cc86551f350ade15b8fc50d923f0a15bc2b716950d667f2813b1fcd067e7f680091fdd06360c18cd7033e0d340a48cb2830706341ac835703050d661a68cb086af32640528c9a86ab395c5a483d11ca90b5e16b8b4286a32d2c143827b15b50d3665480c119550d167518eb71d723aa47558e9d17a63a4a1a1cb4b15c22b8c4f382868673046c0988118865b00041f8832c86632acc550432d87620ea2192caa5181e2a82191c7dd0f0e1e12190c9db0f6a1eba18dc46508b6046216ecb4305ba02d408c431996962b6c6098ae082c711ec0b142e185c22d0a189c3cf0bdd0c4653c8a7b022d098e130826302290c3636882eb05810c16131808e81f726344c9811681ef1804301811881e703dc07980fb16ad0bee07380eb02290bd62ca859302290bce5a2844905262cf203dcb4900f602242fa42f183e6107a177c2e705bd0b7616b82dd00f60b56174811885a72884512811a857f)) (q (ReplayFast.packedGroup 6 0x13be6f083031bc5139e27384ef16a919f6229804108450fc61f883f7022919ee4698b428cef0d2c22346758926045c4ba8a8e8ccb07941b7833c8cc705642a78d7d0365197652487eb146d196e53b83e28cb3113c2288b548caf07cc1e284088ca3028c05289fe8c9b048c5bb81268c97066c325457b8db215ea325c0450ca6084213cc8c1118e2d0c13c864786de0cfa322cb45072a3ada321cd8f0b5222c459f463d827212a414b86368c5f03bc1a58731088d073e1498a630805002e2a781cf0c7a35ec31d862f001518f60c0800a8c7716a46b346399e9e148c7a8454f9a5a067469741f19692153c5a0415982b2011c0f846379fc6067a317c151029d18b63f987cd07b118a6030805f0249189e33386348c472d241e786218cce10fa30ac19b040d17fe0ec85fe829305245a445438cee19a455145398a72150c5aa461183ca079c550452d949614b422443d7967a1fcc3e683d68c1f03043e984d08c1b0a4c52f84d68c17017459e8a63168918263f987f7022d181e53b8ae48bff00dc01945f996962c441f0404d96221bfc26b4035806a013401945f78cd218d22fac231045e10a2147c7cd051d17ce58780088be32d0402e8b410ce606c40f181568bdf0f2c21a45ed81ee09f2048c0af012117ae42a885316ad17a621f8429078e021c08c45e78de21ada2abc36f0aad17964b884388af7028c2bd42579b1e095c6c845e39692069c301827c8bc3378448e8de28bbf366c2eecd7d03a505fe6cc8d9b0b52359c0e941459dda3c0a078c14501e205fa2edc3f707e2158a2ecceb30baf3a1c74e45c19b1e22bc6c845bf967e07342d045b9824a048422a802f023116ce092802f024116a66c782491b21169677c84f31df5168659f8119093200fc0bb459f9692052c5e384288b373d8c7b94597923e046a2cac09d05f20e722c9c0970739164637f86ef07c115fe6db8dbe8af7066c15e45718d8e1ada2b7cbc9084d15b66f0891f1bc50b4e77c82d31df515ae0b7811880132ae40044569879a10fa2b3c67716810fee20083fb0229159613982750229158e13382690229158672283bd1c8d152e2ff854a868f0d4c1a38b548ab724342ad425584aa2d220b9cd0b1a1205b40b9811884ab0f34166413784aa04da2aec11b03fa260c508455b92262d5a2accef11e0d0246048842e8aaf079419a4555955a2acc5ab4551831a2a822a7cfa30cee3e922a5c5fd16a915062a08b488a930ddc5aa45479b7e37522a0c5fd0cc210a20d0c641034114f61a38367044d14de4e289c316ad14d622086f5168503b607480ed022914be55b8aab154d14ae06083d482ef2cfc1048b99041d05d60bb817516a906965a182e7034a0b82294c36f0681149e4428881022d14962bc85770229148e5428b4b0a4316445a4451f831e06b4218451d88fe03a4182441f883e2f0421142db96860ba405a82da8a3324f428bc887126d0b865a182df170a0b82258c6cb0db60f7a1d2c57f07490ebe1d78434894f0d6c04b812087670ecc21a44a3835610c224dc58f0b1a0452102cb3f0ca6066c1028ba5040d1266120824502310b361668b48860b02ec04b830486f7221c1bd449796962bcc53b83de892b1fc41ec449394fa29fc08b4491930a10e2247c999146912367838f09053a3bb47678ed889172d242ff86e5085512265a486fd035e10fa0f4cf551e5207a2243ced51ddd11e676a8ee888cb3abc762445b9d063a621b4ce831d3d0d861b48360871b379c6fd43659bce38020ddc1bb1ba10d7e6dd8dd086bb36ec6eb41b3836636aa04cc0991b0d0d666b68d8686ab02646c041d39ada36020dfc1d3037e128c7ab41d386be3d820dfc1bf03d2126c79541bf830a126478a4185830a125c7804185830a12547754185830a124c76b4185830a12447634185830a0e347584185830a0d9474d418586aa06140df81d31c990d561aa8e84830b0d640c2848f1c250d6619c848d1bf90ce60e1848b1bd1070e0dd84891ba506ee0dd84871b7906ee0d984791b5906ce0a081c31b2d050604c81bb1b0502660d981411add023e09680e7013209d4047430988ca27044e3845b067107063828308828b05140e0417f828a33e40bf835d1a2106ce0a281b306b233ea15bc4a7056d0a8e15184b08a2b129c25845119ef63e2a287cf7d1f1114267bd8f888a0f3d747b645059eba3daa27dcf1f069913e677b8f0c89ef3bd478644f59dee3c2a271cef51e1513867668ee289bf3a9475d44dd9d4e3aea26dcea71d7913660ee8e8e82bb381c0ae44c59c120572261cddf1be513066ee8df2897f377c6fa44bd9b66371a25bcdb51b91002e0058da2839f002c6d041c199f206ca0a2c1c1028a333a0e0cccb19c9067e7ee819e83733f747f0414f829e362a0c0c14f1b11002e0a7800b1b1905460c08d70829f12dc0dc81cf038205440a78d38896f06046ba44b3830235ca0cfcfdf033d04e67e88138856f3f0415b44b19f7e0ada1cfcfbd073d12a67dd839e85473e5c15144a79f2a0a8a1b5cf9106d50d5e7c7835686bf128c7a9434d9e620d320f7cf2f03dd0a66796829906be3cea14cc2991e91128e24d84a31e4e0d7c79b44a385323d1224dcf1109333bf424bcee7092b3b4c249cec309233ab41c6ce9706cb0d5474041dd9ca607720e3ce51038d071672781c486c3392c0df435583a6) (ReplayFast.packedGroup 6 0x15e02b805b09991e8e0a386d31681019e26b8067099918de37786ff07f90d167518344847f2d2c4e9823e8137066c1a4856301360af227cc1990c06174a246ced91de613e419185090a2a04e431b829709520dac7c28f770dae1d04783848d0f430e44772457f9bde0cf41c9857e8f3f1bbc5a4479d8d8e1bbc23e826b0d6d1e6e36c82bc8f33292c2988a3713a5155e3328b890aad1e566c788b31b211e4e75489c71d551e4649d894716ad1e3e002811a80d301a438a462196921884333878d80fa10aa310c621169101ae1a4806a8f170bac1728b548f0f26643c347899196233408b47858f0a1052123c24716911e1e3fb87608c371df430d8aa48f0b051c5a08b490ce610fa123c673048d1e0e5a58a770ec51e0670683631c15053e0a78d7d1b091dfe7608ebf13ad1df62b38b488ef7215c42c811a8ef30d2c0d143c1878210d23bbc63f07621072123cb490de2091a3bac7f10fea045a3b9caa7180a2a7a3b8cb49029219cc1e78be1085908d6014803d04691b7e09e86de8edf158c19b476d8ea209ec51a452984be14a228bc95d0fbe145a3b5c7df126d1da67818f0507223b9423c476786960bec19b447381ae11ca3b2c34b01de0cda3b1c9d30eb11d864ef8a5f146911ce0c684728ebf1b743aa475d9bc20bfc6f1475b932e2664143475995e61d522a8cb4b0d8e0f72290cb490dde14840a444c39562154225fc4c3097e37846f18dd91b9a2eec6e5475793322a821a0c34b04d60d023aacb4b07be302c1f1464783ca191a357c7f10fea054a283c19308cd141659e8cf3077e03c21c0c38116910d361a68506838b0d3428241b5836a07120c0c1811b39053e0a78d9e8a0f1abc28341dd8d5e3da20e3c1c70ac207747484753838e3a320f7c1c71d15040678e81ee81ff03fc08047518ffa2cf239bc7fb167919d657986748bd317a45a44709802a1cda2d5c0db0e110b0e2d385ab0585196e399834b01de0794294464b8aa60a4c3a68b3c8beb196c5a5456f86b6192a118cb49045e08c42b785f48a6b18fc3298655167e221c192451f918e2d2c46488bb0a69125646287b70929072e0e5851e876715dc1e683b2870f2d2437883868cd7270418d89c7026517fe07585fe84eb09d407f847f08e10cb62bb847b079a0cb21d1c66b06ee0e8a2efc3590bbd190e3218d9086b312cc1ac474f83062574113474d94921f8451d474b9332265c08b47498c9e19245aa474795ee0f822c4c5890b1604523a2c8c707bd1d0e5798b4a8e833c6c0f7424396962a0c121473f83c61cf602e80328e772d2c4cc873982a60f9239bc49b0bdd17e62fc8b4a8e6b29dc57983e28bf3273457b88c10bf1134e4e684d28203040408a472781de04aa092c0ef0249134e0a984d28bcf09dc2f3472384d61c72269caf709a51c761a582c089a723042694127824e2e2408f47198b06161408a442f81fe10ba191c3230a091c5e22f846316a9018e0318b4080bf017c03282c08e2b02741b846b19e060a663588f1705311c4e6c782c71b2109666c782591b2101b60368073058101a6034806f05811c464ae89368e1f008400f81728e1b263c5318a3488c73aa42318eaa8e173a544d88e928e130c444ba843888bf3aac22f8ea88e0f3aa45e98eaa87bb2d2c1ee8bdb088505fe2598d7d1b0a05fc5a0470594c61c0e5248a40841b2cfc1078b6f041907660ea81d9022905ae2a5816b02e203da380c0b702310b0e07b806b857a01ac16146fb9686372c1c986459baa37aa1a2c3450c891be601f824504211bce51f8bfd14691bb60a9899708710b5617382d4815710fc05584288dd703bc33b438f93ba278408b438b9bc2378c1c7892116ad0cf66f8838b1b96375219ac33d17120cd2373cb45029a2f1415946e3822a0bec01945e18bc215b408d46e193a61b7e5248a3684132cfc1a782088db713c412d42f18c7e0bc2025c0ad0096046236bc6af1ecd1b4e5a48669087d1b465a486690851134e5888ae489a3134c5e284d08d9b28ec0bc82f28d93000c276811885e30fb417846c5835a10fa360c19305791af605880b707091aee1ad82bc8d73064c2e646b580820462103ce931d6a39fc22d41a3824201a4091407f840e01fc1044081857a0204160418b8316068c21843af88d20f341d746b3817a04621bec98f09f5018e031837d1689172e30083b70b9518e60378069057513f60788cf289f7298c3fc8a34856f292c14984fd147d04ce099811a83e307c415b4323864613ea0f4c639064607a21abc1f106ad06fe2a78639064605642b081bf1ee90a6619182988967153c25943618ac20d820e2c5610389071e2b081c689b3158426c41818a9e06020a8c54f02a102660ac854f0131053e2a7814e8377153c0ac81ba8387153c0ac81c286ab05642a78354867305642a783391bf506ce2a78159036505062a78159028103c62a7815901e112f600584bc896f002c25b451583e21452151c1f105450dae0f8836a8a0f18e428345058c7214120f7c32303dd0d361918f2106991ac631c8f588d5f18e47ad46ad835e10c2355c7f313d228d234dc1df03c60452347c0ef0a6216ca346c33d17220cfa0f6c1eb03da0452345c8c711822d0c1b7827917220cf2344c2af1bdd0f461e88b488d0f27644ed81168d0b2cfc022835b04091a0e29886818072048233fc039083d))) (q (q (ReplayFast.packedGroup 6 0x2a84558818f167d04462338b40821f29dc5a585211681043607580e70a49041e5a589d3092d032e07780cb168a2cf41be8c10820b159c3348a9e81972cf45a28a630e6e043a05fcb3d01de1cdc0658a4b0366039c075852506520ccc1e78b410ce60b2418a80cb021a2d0410287ff0e6e0cbc19980ef01ce03ac05e8d090196044466f810b14962d0433989d314760f3c59e87ad0f32266c1798453089a3a5405f8f8d072a39fc29285050966053c6d8833d19e635f40bf8daf1b8a12fc0838dc10606131426c84df05860412164cb4b03c20f7437781ad094a119a0d9cb4514c6043e4c78a38820f1ffc1df8355056218ec0d940cb81ce03ac29283290666154406580e701d61494194819308ce2d02065c0ef0196042407380eb167a0bec2928b41020e0df44e94107968a19cc40a809d0bc607ca065c0cb01ce03ac292832907620bec2838b4082070d940da40cb8e6e03bc07380eb0a4a2cf41948103168a032c12685071681032e1df87ff0e6e0cbc19980ef167a039c07585250196040c5a28329072a3a5473f85050966053c19e8db1083a01146b385df1b5e371425f8cf3017a34240878cdf0cc6370418184c509b2137c212844d0cfa189c7c683cf063e041c0828b408587031c5a183ad1681041e1e7841d0cfa011459f80c716822d0c33986fd0362016c1c180f6820b1dfc25b80e701d614941458f5f01de3c3c19483151b6e0e74283835d05aa0bfc17d8dcb1bc60ea41d7835f1bd60d942418ecf1c0a06d47db829b037a1d4c74383451d3a3b2c7598edd1d923dc4246410394c6263c07240cb81ce03ac29283290666154408285a7019616ec07380eb0a4a2cf40778329062a1cdc16189d3020e2d1400b8653167e09341e683a902062d02161c2fb08ce2d02083c98f09f5041607380eb0a4a2cf4077832906660c5439b83dd0ca62cfc08285071681041617d89d30e1a2d1412681050cfa2d045a2864f075a040c5a180c7058504162bb85ee82072d1433983cf0bc60eb412a848b16861bdc25c80c7072e1f6420440c38caa2a8205ec73701de2d0459e80bd13ae1c345a28673065e0c7c0618107020a040c07580e706520c54292850705f6093404a841d0ca62cfc1d685e31686062c063821580de0e7205ec0ef017a2d2c5a08b3d01d6039c194873713a61c345a283cf042a1494283421585f609341d441b784f60f7a05ec0bd167a03bc07580e706520ccc39b8215167a07d424d86ef168206b43e581b713ae1c340a48b44836f2d040d686ef167a1adc4e981b6842b0bec37781f7079a1834072899b075107d624d86ef1682110422181e113ae06b43e581b78dde1c345a283cf0ce616c42fd418b823207cc1d584228297064c3cd40bf87da1eaa05ec0eb01ce149440281f5101a01c459e8329063e0cbc39b80bf018e2d0c0c584ad0592030c05e814a83172d0c16b81b1168102f605e80890231031e4ae88bb0a31030e014803d042902fe0618805110e07d404680c7101a02fc083810502062cf407780eb01ce0ca418f8333062a0cbc2a8881303160df44e9418b968a0f3c4e9818b05f609341d883a9083a127c32a87490c3606da0c5c1930d5a0af43af8b4281872cf40778737102e07d404680c7101a2cf407780eb06520c7c1998315065e19bc53b80c30882275c1be40c3879e01c405f8a771696110422181e10d86127c0c5839b08ea06dc05e8b550232030c28f466f879e023406380bf020e041433786d5073601ec21587010b4e16bc20d466f80e202fc08180810cde00a401e82148cdf0f3c07b842b0cde202a40bcb4514c6263c072481587d2107a380c07100921c02409c5710d8e1b040fb48118abe06da28fc029082107d6402810301d6039c194831f06660c54292839d03ea2042252c5b10bf507d645d851f094a07d2408cb3d06520c7c39b8b41101e257428c480f968606c4170480d865e0c5418f83290dfe1bbc37286f70cf62d2c03880bf0206274c18c874707c2148c36e8c1b01020b04046880b005200f410a480b823203dc05887490ba920160838105062a0cbc4024809810e020c1074805967e01c440280b1016e201e329841a900b05dc59f849916811d1e5a589d30e8d19ee37786fd0cf62d2a401ce930e0e3a5225bcb491f961bfc7e6433d8ffe36c425b43039bb60cf217fc30305fe0462400c26b0aa11ffe6d2826d1b4d1a265a18dcd1bb21a223fec3b10ba317545ce85d08ff700f408c47f58dae3dda3f8c98b1322045a3f7c04708391fa61c6836085e3046402082f0811f02ec236808e8fcb087c235849c8fc71ccc2ab47dd9a16342442e885b16ad0e3e08b838f0871061e0c9818689fb13f41dfc3bf167904f609e84488fb707bc75047d983e60be432c47d7968a0f0c2af84088fab079429447d1814a028c50047cf9692126c1e786c48f97126c23347c5876e0dcc5ce85d4826713b4510813286373aa418d8eaa8f8706d46f58dfe8f833aa43358eaa8f7f11a408a47bd810a04623ddc6090e191ebe3d783e48f7319340948a4b0ca11ece12f868c832306bc0c841b58f0206d21b0c78106c106f63c081bc898b1e04262415d8f0205723d7cc0707c51c163f08704826704cc08c47ad9496263c22489d28f570e9431f86348f532d241e7847500fa10fa3d3c72f0aad1e96149860d00ce1c0202dc1b10bf5) (ReplayFast.packedGroup 6 0xc0417e811884df0bd431a41cb84de072a400c5dd0c7616c23d4cb490dde1ea2368c1a70da110f621d843d18122d0a3dbc7b702310f5603183d48de32d0c37881b105ad19166df8645036917761ac85dd021505564ae81548f9715f43e5455196921bbc2a847ff9692069c301859e8fdb0b9c3db47e78f9e0b723ecca5906e91f2e39783ed0cda1f2a3e7c05508a61b9a3e5cbc103ca18d23dbc199057d1e2e3c582be8f6b37ac0de47b38a462a7a2d0c01b003200742d047a59d6e02ba3cec7e907260252128cb4b0aea1bbc12841bb812a06ec1c987e88413082459f479b8e5e274c5a5479381ba0b4a2f7cb451d2a0e542f7461586b618520cfc4930ea904e609c819e868b29241a247898f9a0f52156c7f905591e06781810086930dbc1a441d78ea63a820c7c1d7031d1dfe0038b56868b1f841a246fb8df606d23b1cd0b0ef6342219cca7906711d7e07881d28eb33adc0c0444188fa11023a2c0450a62048239bc6cb01460b020bacd0b02ea3422220c6ef08811bb67798f06812b36dc0e187e9012a06da2bcc7d905ee19622a8c013001e1f3a04dc015001a026a1aac94506a9141e06b80db0dd913660698550898b15e41338506838f13140e3415d82ba071a14bc4c509b106e60ae84d8827304e40dc40af815e0a5a384c0af1dbd06060578edc821b0604086414f829e04320dece050379042e6cd810a8e0f1bfc5a4470194be1e92351c6a316951b7e4e982b08673272c19c45fb8aea17ea239c0d308e516ae06b85aa8d93004438446c38ec62d2a345c26d0d151ae62b981d10c8217da32dc25f0cb5153e4ea854e84fb09f45a443b388d20eca35bc2710c33025c15e43619a16342430c8172836f06dc1b0449189223dfa359c98f153d1ab616b806505bd040e6f5810286930d243d941b383660d72351caef07c519ee52f8609147505160a2810082233ad4088466f8a4615d41d746659d0e17ba331cb4b0b8e1d52276c06302850cf619e84ec89530f3c25446178b1a163c0ec86168c7b01cc267455181b215422eac5d51732173a31bca4314ae28fa30dc73107be2bdc5a5438d871a0d8230cc0050ef5010e021880683bb07747bb438d873e0e320f4cea91d561e4c0f445619ad22cfc5a08d7d0b52158230bc2fb02b5081e0888707040d17ee398879c8bdf3a742b545e18d461a4c15e44f19df23bec274c4e909e22d522efc801169517660b7816a8b8f2a04143828f02a513ce70181bc826713cc09945bb808a0efa2d8cd99021507560ea81908b4f2d2c53b8758816b02d4171454f8f6e153a2b5ceb30221159e5a58af7119a0f7a104c045041115860e981b289a3019403984d08aa31f9c36f454f917e18b2290c44d07cd147e5d782d8892312447c04517836637021cfc1b306bd0d5e77c8efb0b4a04ca08fc357073e047a14dc45b0f820a6a099ca250265141675984ed82223b62106cb3f0692073410644e185fe00142f040bf8dae3ee405f44bd9dda1ac20dacdff036912e60d98dc11ba912de26b80670d6510860218453084102fe7bb8f8506d602fa256cb4b0f1208fa21ac3c9086912a603381f2894b0cf408844918c2e186408c448d8f2e050a233c1690ad5119601c803288b31b1c35c444388b60a6a1eec0ef0ea21c3459e43db917a22fc08b43bf8a6210721d7cb4b15ee1d121cdc1a505b90e5e3a586e086cb2ba41f0435591a6145a1a2ca6314790cf674a8b451cfe0e542ec433992ea1242197c25f0cc90ca62d28119063f3be42768efa862b3be477d85a50d920b4a147c7b5051d0bfe6f082ff1bc5063e0c78430823704c408d42c98352105a161ca9b07bd0ac64c7870485573be42748efa83d3270408d41858952047a0acc77f077e1ffc3c081e90ac205642a781851e250a8e3ff83bf0cc506fe3bf87ff077e1e040df429b8efe119214bc77f09c107d63bf829a81330efc04c41bb877e1ffc0dd41c3877e1ffc0e141e1877e0d520dbc3bf0ffe0ce20a0c3bf028103c61df80f083671ffc158417f8ffe12f2005c7ff001636cc6e44139896e04e208fc4b7052d04463bf8ec8821b1ffc6d8410b8ffe36ba057c77f1d95024e0578093085d042636e86c707bd041e15583da819729243f68a36817f12dc151863c817b148c2fb8b48812b0abc6e54075865e0ca4086810900ea02542184075865e02fc199832901d6032c0868075017a265c4cc8289020e266c1e782fb03ee0ea2084c32f06660ca407580bf0196043403a80bd132e2664144810713360f3c0c982fb03ee0ea205ec1e107ba02542e38430812b06b45a04075967a03bc07580e706520ccc39b8109019601d4333810d079e2cf40778737012a02f41f6809d01ca298c179862103e504260fa8b4a817b02f439b8798817b032c03a8667021a0f3c05e8b3d01de0ccc18a832f0e6e0fb431380e50dc2298c08f841905e5025605f86ef0cf6041a03ac10d019602fc0758329066601d40f08a77012a19ec31b8af2812b02fc19480eb0666043439b832f062a03bc0738b3d017a032c03a81e114ee043c3b082fb079e025405f832901d60ccc08680cb00ea07dc2b840958222042c0848af3012a2a84498888d111606da04acb3f0caa01fc104824d083a012c04a8458822329dc0878b3f008a1e6408f86e0821f2ac44438aa080eb044403a8887031e2cfa03ac075021e)) (q (ReplayFast.packedGroup 6 0x28c186486d96220a1c1f2484d909a2d12171c0bb054b0a94171486b923a0bb45a1415f968a154c0af48698ac611da433c115025a025c0a981090d750d9658483648f1315fc279458f943218a226eca630d550ffe25b842a878b2d241e2860107fd072e2c781ca89b7136c26e88031d41074e27e81d28e07272438147759b0a16c22f4cb3d0eea1e2408b423b8db21fb2015c02b0bd208ea42dcb450042008c42d4865878e2d221a9c123015a0d4a2f3c5750bcd01fe09181a300fd218e3e282d48aa32d243398550851b2d2c37785750519189e1f6862690c337646f7446b96961bbc235844490bf0c4437f45278a4e1daa08dc795023521762a9881c90b7154c2ec48599496274c51d43fd91a60ff2148cab10521092612488af167d030e291861d0185215e5a281f30ce6202c28f485583e60f140a6420d8046007c59f819509320832429c20d048a2cfa2eccb4507d61762170c45d05c1213e08285688c4f18fc31345f78c7e17da11ec5550521021e31f866d0c6901f6043807d047921361e482f2909701d45a44849931e20ca423c99902851bc63788b428ad315a45a44845835210a2281c50314961122205cc030815210e38c811503ee10d61d8843484031bbc10048418aea152c2e9401181d600e4008423d968208ec5ba823c8ce31c3474a8e7f0fb50b66030806f05b1046e2e0811b049d18be135862e846b2d0433881b104691c464698710895b265c4cc84ac907f2a843558152874304fc4438b4106de0cfa1a9c1a30742107a09dc35302750e3e08b8985071d20f60d3811889272d2c4ec84928ab72adc55c855a901b054c5a546578ff22cf2120c3f51019065e1208197042117b65a485730bd9147e32b811882b707640ad42858d360a1216bc51f05ad20ee1a58563067d20e62b285568673263419c481b969615f439785de8c27031c59f42eb85d6184c12d457b86b615ea40cc035022912265a483cf091105ae0b588188fdf13e45e0881a8ec71df4333877281c7038c0708763167915b6157856d16851f9e1f687ee821b04346c7814f02a235a46b38bad1b211cf63f38b448023004439e42618ce6098240ec81d168905560aa8b3c8f9f1f3c5a2444188822d2a1d4c3e907510a06242828101ce024240bc9e9102d061e2c081868a0f279c2834837803a006412748358046007c127476996822d2428e84c507e10286023812080ef2d2437e82ce804f02840138076805b1024016840282ef05dc5a541018ed20402254cb4509520f3c20447bd8efa2a922ecc1f304c90a261448b4a88bb08ec01587bc84cb2d141328b7508110ffe5a4842b1746109a0e4c2e7039105ae1ff8b4482d305ac2ec816901ed055e22e8041083500ae11d802b02ad20ce3fc883194c60392417cab1008a2cfa076c0ed0d060452416ca77021d20ae579877e87530f2c1d44819968a154c0b042f3968a0a4c1798b7504c9128e12f81df0326128a3c6c78d087d19d630286748087114c021481791ae18b2310cb49105a04621e0cb49079e18821d5c3ab0781092e08c83b704951f96277824e8da32d2408c80f70da10a6678282988e9b274c3a643b993a60ee21dac3b50fc920065e58410827b1d2c09e42d1869e0b423fdc115049a1cf634d873c8f9712cc5a08d7d1b0a20022bfcdbf0d12376c2bf449d87761272164c0f702320b5416447c98aa60f3c033477f9696274c1ef46ff95622a82274ca1f09d2288c3bf41b79b9a06da314ca690f92284216fc0970d75095e1d28816849f363c6c88b4104ae093a0d7cb43022a098c0d782de82ef234c1f2407f82ee01fc3fd461584d219da28cc26d0ced0cce30a8b3e862f2d2429282cc85671c843958b54842b1d741b040c787da0acc10a80c70a462062063c2b31696085457b88c70f9619b45a4882b03ca18fc31a85190666060c399879b06560f8418b82c30dfe032c51b87ff14960e140f98629167a031c413482d81ee0f14215482b8ff22cf2414c55300aa01740b184b6842b085459e481b8332180c2e7449396962bcc249436381ee174210ac887042a15cc5a44129812e04a210ac81b0ff20acc5a589d30f9619b45a483ad0bc60f3c5a1895d11a61dac0b381e506c601d44148a6305e618fc0f98635013a1c541958214905328ec0728a4b0c7e109431a8a9b03e60cac0848068903719b440d863f10191f9e0d2881d0fcd209e5a181b106d9209652c82c68d77066c35d449389260f7a159c1e50afa19b4397863f0c6902de05b844a81530acc054840290471fe4063476b92ba234c3b5428985120f7a410c6290e2a01c4267474586b61d12378c0bb0de12076226881c903f07d4271445188a20e122bcc44d08a615e22a4c3670a9115e617e8578903b0f0c20447cb87da1f2c2b98b48903715cc5a448199696231c11f47cb875a1f2a130c6fd1031061e130818690330f3c02d4817822a098c0c347cb910e1f2a0cfcb4b15e6067a3e5c7cb167920560d681628f971f2c5a58b4311a625743b588150cda2d2440b866d1782203240bc16706c624f40f280750bc62f041db862706fa0cac3e78119013a085438a48158f96274c5a5476b928a1daa409c7f10e0920360f287330c69093e1278118814f02cc053480b80aa0aca053c0a708591cd639a8b4a8577020c15d480794c61fc40724805823207cc02a844a85fb) (q (ReplayFast.packedGroup 6 0x12642b742c3969219cc42c4099813216c2123c1f509e908265a4858d048d0556096888c80ff2cf43fc8154806300c403f8573169105e64e9870480ff177401889d30be2181403f80c7168a17bc27d8b3c80ff00c42ee88c70e8e1c1c30282cf13a6212c0f28b3f069e190432b8209077205e4525804500fd082601886570bba231c30289d315ee2d141618b3d0dc20822302c031169219a4120c63f048117c62ee89d300621cbc2f386050c361814018872f0bce17c41f68b3d10662d1230dcb3f018e2d1427d8b3c8c0b00c40f28635169117c6018872f0d722d222f3c98f10de2d122eec81b00610ffe3028a8e875f04641e383fe84ef06b40a4403180622d2c1d782770d0a208c59e42778aa22d245a183ad06de09dc2c685f10de204522e0c0110f5d16be2e087950f1d098607b82608b430a4c2a980e48ad32d240d388090f7d125623e884888831b1c45e824a875f2d240188b4b0aea0ebc398826b08810ebe5a28849167900c6018840b0b41016e292805a87030f0c42d43799692078c34d82d78a4a15a2102c95d0bd100c64e98b45040a168459e88c7006221245a4832d110e24f42ee82d7018202ec24a869b02a604742b28378806321242988b4906de19bc37e81b1075e14d430d847d04ee179c359877d085216bc3b4803110460e0216bc36f0dfa06c416b48b1931e18da2d0c2051686208c59e4209967e0d3c0e685a110962d244638af713a619bc45885910292194c10e820891932d242ba8474918b375427e88ab0a2d230e3da87da840b2cfc1a780450409081e7448e9d040d22fe36387ee917b1b1c27c46b3910e1aca45dcb49078e180421648b993362a8245bcde310d63782011c02300420c6a06ec0dd01be07a2459c01900360c6a458c8c70ff20df45a2834f16920f3c3398af70cde16442f18621008a200435781a2915f39fc0c0478f8f1e093a456c3ab023120065a282931002073a455c83506c122a608482009117218444546358cd218fc31a43cb87962d12401cb3f1ace1704401411182223b62438cd8510e1229e1f5845310f912e62e084b88e1315ac38448598ffe18820c0ce87030106ce28b81b288172d2437e840a86f3149408a8379032610c20c0c859030110f60a3843c914b2adc5568aa28843212c6fb42ef96921bbc24d842a85bb1c1c17782dc8087108442180428c3b148c30e86550649127636c849c9147274c572438d96863734157838c91430abc3e1489f87223b9477645ed969219a42f6489d969215d4167489b86fa2cf2285c99b0526142c51a48439336292c2808a368df31f2c6db857e8bef3a1c42141d183a21be22bec57d010d13562678bdb09a90da6744836883f707ec2fb48999db639fc22147bf969210b45f28426867f11b43df42bb81120aea19dc33f17560cea0f4c1e9072a2d1244ac11903e621f20d4c603035121f6298887c835306a421648038ebe0e7a0c0c7590302200c74e48939d9e27da448c36f01ce08aa447c7f90ec1223600881148f3b11343ce488b89e61f6a227cb45089e15342044885903a0462431ca4b0a621122094c34b02510d6617480f710c508e609f823882170d640858d7d03a521461cf81028fbf2cf4090812b0fbe21440834881910e21fe3428b4090fb010420f487b8fd2093c1cf487983661f0c0da8877855e174a439c37f19e521c62d8863b01e121b61cf863b06bd21765a283eb10b917161c285c50b920af23a9c1f704a1174e6e5839e8a430edc29045cf8ba62f042e7440b90e22d22078c0f1021635f43af417f82fe102a04cc37f0131060675c81808e133ae438440af9d7202ba26dc75309b521663a98ea283df07bc26d484383de3a8a0decded037906d66f681b4821b04346e1414f829e370a1aec14f1b89002e0a7800a85470a8c1ae435f85460d7a27ec2a31b810d6627e8358896713f425940f181e20d6228fc51f168920ae4368b4a832307640c8408787da021a2fbc5730bed0e3e3f8838e8f5f0934421431386262d221b2c36516951e264158b4a886b0fa421a46af8a622162148ca7705210bae36782ea8927036c249401187de0042083c10716791a263d78b4a851f276c14745dd8d5e1c422b0ce7f03710dce2b783730931102e25f878902b90a5e4c9829686ff03c4259430394ee0dea14bc79708e506e60dc837f167a33cc07885dd02a2053c6e2840b052e1a242bf8db706063704411856090e306c43b847cb9686372c1c988608f3b0edc1c241b986fe05440a78df70372102c2ee80f119e5184e5a589d3051e090c1cb45858792073a205c00b1b8a12fa0cbc653032d0dfe2058d6906fe12cc0a7800b0f96371425f82970afe1a246db88231679102e1bf84b3029e002c6fb81b9097e1f2c6e2437f81e233ca16cc40b167d070e0208352836f070c0db423582d22d045a1837f036208d416c80f68343068430944598b0a11620dbc79d036d1fee04482be85ab008400c834b05aa027412f839c8bdf2a6c25643138dde0c4a22dcb4b02a608fa103c5ef040e15aa088c56b0222200c22d47458fd2138641b879509c11cb61d885cc879719cc0af424796920f2c123425196961b1c128403b822a00ec3fd440f812e1d12147c8d7051d102e205840e8c6b0fd439686348d03028c29f834b0d0121be1f681e5010d06462b2819102291d963998764861b) (ReplayFast.packedGroup 6 0x2ac0288b4b075a2d0c46082cf0e0e1d1a055c80501561f244e98590806b00c40778053006a0dbc11540ab969212040b1859104ed00d60558b43012201445a580ab15022a0c5a28b4313a62d244608af70b220b3c53b8053006a2cfa048c05116962d2419680ef0696131404e8049023a1a0c0a9828f167901260778563022a058c048403596920cb4018834b098a050c0fc834b0a6203bc020887d006a012408a80970e4d07e608c80f70bc61fbc0cc81a7054e0a5420b82230d19050e262834b0a6203bc1fb83f1025a025c59e81f902421a3c209840d06c502ae02880ab02860eb45a140ab806203bc0298b3f00a22d2c5a28af713a608fc344875504da1464345870716861f8c1858b49036202aa0a1cb4b118208fa055cb4b15ee2d241ef8567048609b4407838301f61dcc3be80ab08b9014e0288b4b13a6090c1408a811692014c1d68b45045a1eec59e405380a22d2c1408b4913a62bdc59f8b431182164402981430d3604b40a9822900a22d2c59f82811686014c4e9824315021eec59e4229968a19cc0a483cf167a08a42f7848e845b078c5d3832d04661a6a0a1c05116962d244e98af7118216445408243079a08b40a18b450ce62cf42f7854f0de1050e3dd8b3c80a701445a58b4913a62bdc4608591059e17e454081e303be058c196869b025a054c14280511696274c1218b4911820cb434d8b3d0c1204b43a581df03c6058c077836503ce079445282a100a22d2c4e9824316920cb434d812d0e96079c1878053167a1b7c30481428543298c3cb8a411486291c36b852b08ed0a165a283eb0ffe1f2444a41438f2e05940a1428180a22d2c4e98af703ca2cfc11f84ad0eaa1a2413687730e0e1df413acb43174e2d2441381b101760de2119c0bb04ea1bf40d885650549082e0c2813880a30144342420985021eba093c6bf0275041e2e48656817f19e41bb405180a2041c2a880bf04d62d24018836f075a082434f82fb05420a12028c1070aa202fc1358b49006201442c6869f05f619da028cb3d1686153c05f810713a6049c39887250e361a84269820b15022a0c0a986090e9619743cc8050841702fc59e89d30e62153c26986a10e361c940838b490dde05240a388c104661d2c281844914920142093c1070aa209ac09380eb01ce1eba093c0310ced01460088b490ce611d41e785510dde122c2fe81690f5e039c14082c30082048c093834700a215342664107968a041c5a4826b017e00c44e983dd06de0a8459e820b15022a0c3dd8731065a0a12105c98f006202fc4e983dd169209ac1b782a103621e9c37787730efa0de41154107969215d459e8b430a9e02fc4608b4513a60f744c786df14c62bdc5a486ef020e2274171872f0e621c9438d86930a0622c4224848f148e054c4518773161e2c243be8ab70ab6082c2f183db02d20d2c14643db93a6263c2248af7059a173c21483d1033a051c471823313e6141c3dd42e3968a02fc01889d307ba09ac33b42a183621bbc24282e308e10a3632687150d69041e59e854f131e02fc53189d316921bbc43a8ab114ee041c397873109861bfc24782cd110619d2083c031017e274c1ee826b0ced02fe05f840b006202fc1b78b45020e275c242848307ba1a6c115410784d609445a440bf8e0a121424180bf0aa2223205fc70508fa3c3c0188483090a1a6c4eb8b3d1686153c1468ecf04d62d2437781071bee2d14531898f05620f7451f848f0a7a39fc52581b907b6148c18883ff0e5e1c9438d86911f1a02fc0b487be817f3d7c74982cd0b9e128425d8ef91dca35f431d835d0f9613cc31387db03ea138c19180bf0e8215643ac87170542096a1ffc0310ced0f6e38289d708fa2cf45a28a631cfe06e4247898f1e1e2d0c1468ecf16921bbc01881071bee0ffc2ba889d0d3a1cbc3488f8d0ee61df46be863b06ba1f2c279862703ea0f6c34e871b0e4a1c145a289d7131e11f459e8a63147e292c1ee82b1169205a43df43db88520f6c7af82cd07a2128425d84390bca3be477283bd0236138c2ea83231ace02fc0e987410a2e1e3c2ac43db828e1eec1ed82328f7f1314326803903ed1e3e37d88ae8d3b1c145a289d700620f74135867687ff2cf423e89d714c6123c4c7854f16921bbc43a8b0515621e3c397869d09861acc166897507fd1e3e01883dd04d619da382c26b04a22d22261c3d1079e2d144c784c313a216aa146c28d16910dde1bb88108de3123c0a9410786fe33ca079c0f3020d18ee31d810a86d73e341b546b381ca1fcc35946d792b6258c5ab448f8fee123a359c18d10bd19be3c3815289a71e1c26946578b860e12116c229045a10fa05fcf5f16923dc414580be8c7718ec3ba441b8082114c20d40dd9dda0374282409981e218ec04c40bf8a1e02fa31ac5110a1e0a2c7b7461b9ec6186a313ce7f03dd142627b8eed0646130428487410a2a1fd409c8f8506d60612287c6d70a1d186e36b8f788c273bcc78444f79de213da260cef11e11002e00584c0897f002c25f45159f6e14520c2cfb7030918167dc85148b3f3ee40c240f5946a03d451b43d9814a0f621d7c3af169101e630185cf00f2167a2f8c7e10c2517be53188008bbb15cc313438187022d12151c4fd0545124e06b84928023003400844fd821613f2120c5730cd209022d8c09102290c2618483848773))))) (q (q (q (ReplayFast.packedGroup 6 0x7cc5a48ad7161e2c24605870712ba059c3fc893b097a0a4c3578375083e2ab402087bd0c41130e1358b490e0e15d42b844c180c617a225ec857168101b62fd8b4880bf0d2c018809d16922c441e78ad70e0e017c036848305f615445a0406d80620274588870709a209ac1ce405f80da1aa402f845480db134413586c70e39017e34b806d00be192c26a44558e2a01a434b845489771d0425cc31505a7175c77282d2806300c45a044319d261f6c7678ee50bae22bc1b5832305721d042ac843104ed103620685d086db207c3ac836c896f297c25b44518c92114225bc7e10e0501460c2805107cd068e5a486031089012e0d1804a83db1cbc0f644ad89060ec436444a9903e06041b6c3230ab20db2169c2d301be09da1b6c74105732d247b8828b0415090e1218a49057102ee05d836c894b1f4c588855c824f1514327871b024d12864c78470860b1214182435781ee148408c42779dca3b3c2ac84c104ee0d5a169cecf0302175c06ececf0ab2130406e82d28903272451f43899692199c1c444779dca0a7425e44718ea220c459e44618dda227c309445d83c209ca22bccf31ace03c459f84b908ad116e6798d670ebe200c13942f785ee0a9a22bccf301e2231459e427399e62cf41cf88ab04e511363048806822339fc08840359d9e06ec7768034888b1f0c2708439836622842e981b4886b131405540959af60252035c26b00d500d67678034840f1d042ac84c1040e10e21b4cdcd16860abc005411186d204421bcc583090610d21b5c3790f4202ba105c7f50a1e082a070cecf03763bb4260874106d600d622280e100690dae30d863507b60dac09c41bb9d2606ea105c3ad07ce082a222cecf0d621e4c01ace93006a2d121b5c59f07ce0dac1458f6f0b3510e61b481111dd910c60018328823f3e0c288836b023d10a673f8110882f19cc20b41f18bde1bca08fc11f03e204e2212c7e1051e0e5a0e5c0ff023100ee0e5803a883b077428883db0272167c02883e6882f01542f7409388fe09a404943ff896618ec5a041bf96820dfc438415982b23d940df436b9f0e0daa1f3cf8506d5047e7c6811e87b73e3430243ad9f1a14520f8cf8d03e102be05784f683eb07d427b43838f4a13d21bcc0af09e90bc62b58eda812302445a5407980f22d2211fc23f05e109ce4368b4083ab09cc0ea4377838e189a1b9c4f302fe189a1b1cb490f1a12a209bc66108c204da0f6c1ed0bb90d7604c864480a72ac4029409981322d021a7c01f00362d240d385ec835b02d46e5418f8b1606b4133818e869307942ee402b96822d2437e81b1016a00aa1a3c6f70dca1d2218acee5053a1562187cb4b07ca306c1f042a780460a9a185cb49079e19cc21642fd8aa22d020a2cee5053a0512102c20516790bae42587d485d321ac2cb427989de09e216dc01905b50b8e6db8d671b960d7c5a18b3f0e8a025216dcb4300420b6c5cf839a85c327bc50840ff898a03fc34d83f110310b5e76c81410cc906965a1836f04be0692153c8b305fa1c5a152c19304ce10c2150c7a308290a6e5a283cf0c96102214ac0190036215a09bc5fd0c9204da142cb4510aa04620afcb450ce60174200815e816b1bf412f836f03620ba405a42818eb61cea0a0cdb71ace042c6df8b3f054605043e184ef1b6e21e43e182798ada16ba13bceed1166141213ac4bb098e1112121ca8302a61fac1cb423f8c7e0fb41db844d084908ce3a98b4a845b13ac175422993a62a6c26c865d02a5084613485630a4a1cb2103cdb70b4a0c7c43d88b70eba0c520fcc7b510ee06f20ddc2071db102ae19681148123054c415405185162d2201ac6b10532169414d8478806302442058031168a00d41a781cd00a22d2c4e983dd04f202ac59e40f596920b5c08a4031812200c401a81cd069102460488b4900a22d0c2fc83cf0ce62d2c4608035069e073407a8771035a069c11f89d30a462a0454182cd167a153c304845b0e9616840dd811d16921dc40d38523079e0b340d68163114e12da0ddc4490be2039452580450ca617bc02a821d0c4208440d185b501ce093420e40f580a22d0c5a588c10e0e1d1a048cb4500a22d2c5a188c1012202ac59e4091969201445a180f50376148c01a8653039a066c048837283772d2c460823e8247115c1f340ab969608fc4e980aa81eb2d2c4e985a6806b03d401a840b168500d60288b4b006a148c460823e81eb00d459f805101ea0dbc5a5852316921bf40d8823f1182097c3568b45131e15cc3b9877d117609d417040f580a22d2c5a188c1006a148c11f4053831a0c9201ac051169600d47878d6702a22cfc0188df716923dc41458053075a0f3c3398b431b96122c2f188c115ee274c2fc878306ca08fc3a3859104863b947af8a81161e0524167842b035a05cc59e85fd0be2153c30487bb19be116c0c6874b01ca168451b80f51d2a1584008839510c6042c2f78a470e26137c679835d00c6015427e87cb108e12dc6be86fb09e6011c19f81bb03ae129476788990f4a1d642848f8d10de0fb438f83a30eee113c0b4834705f6048a0a1ca770dfd014e0288b4b0062050c1b789d3168a014c1ee822a828701445a5803513a6090c5a28af716861d5454087bb167902ae5408a830f7500d60288b4b16922bdc01a855300220fac1d683cf0ce62d0c2f188c10bf2) (ReplayFast.packedGroup 6 0x171a0a5cdcb10a104be018856310cd04ae180825a8253025c2d9411f80962d241208b40809704a459e898f09ba298c0258b3f00620d2c5a48c0b0e0e15cc31f87ad0942274c0bc811f091e054c08487ef06a6010401c824b00d208442b1819d00020f34226818d054104a60038782822f045c304848c823f18cc318834b07f20fcc424876e809704ac5a48129023e012c5a08b3d03b607ec4248614825704a408f8707025e066c1a58407080a058c065812b168104be5a4804b0d722d02095c641169215cc0e882cf0da104a607784a0823f2d240c78b408197158c2d8404b819618c430f8733008a263c0ed834b094215bc08f8a491496012a08fc79b0e66112459e40cb869e2d0205ccb490cd2162c36240b784be191a059ccf3167a36dc21c87c303c202c645b8214815f099c0a540859b6e1ed413c81f880db158c30c405f8bae1c24057832309760ae202ec8af03ea0c8c10382b880af15cc5a440278216151c0188db68017002c25f83931b6e053a003c007004e263c5a24007800e17ec5a4403f86960034434809701821f7a003c027168a2b5c59e84fb14c628d41358751000e1cbc33b8b40800f1c1c5888ad50062009c5a28b3d15ae13ec53186f3146a1d4401f8b41069609ac33b869300d201346b387250e361a7c3b98ab70efa35f42248a4b1bee3c3c5878b090c6e291c0ff87130fba0e2c00380359d2639fc66f81d307fe00c46db84390bae12cc0a7857f09e61f6c1b98ee51ee22d24145889d0bc6046418d85b3008204dc3848cf301461934278838305a606dc76781690e8200d41c3834d03ba372c0ac811e809b073444e83b8807f1a145a0403b81de11c2013cb49004e19cc5a0402780da2b5c026899b004e0a4c5e8850b056e1bcc3a88b3f169201141f484a700762d02013c70716922c441e7803100da01340138b3f06b62b5c02f803f010a025c02b8b3d13360fac02e4085849a15445a0405f80be1c1c05c862080bb1124525812b024200a40f84027967e0d6c5a4878d032a017434a86a7057e126c0138085004a083a026c06d00be1c1c05980cb169201b459f870700be02c4059803106b60f3c02e80b7009a2d02065c621017315d45a440b38036007459f835b0b7e2d02058c06d01622cfc5a0819b10a502c659e8553052600c41358b4900da2cfc02f83cf15ae1c1c05880b7017201143d6898f07ba02cc37984a68173017c3838b49079e00c40368b3f016202dc08c829304d601140f9828501722d041688677045e1a7c18940b383e6011408c818b0846056c059829081731d4407380eb0d5e0bbc0598422816f09ac1ad8b490f1a017434f861681632cf42a9829300da017c56b8707109625743fc837d0d5e2d0459f8045167a0a4c5a483cf0aa2083439f811903e60a140fb842307aa02c4307405d84e2025c3c68695010101360368b3f0e0e07341ad8b49079e01343c68569006e126a026c7071622017c59e8b49079e046405c86a50936013402e80b68173046421583af01721254204406d80da12142418b4903da01b4350848304d6032c09f888705fa1d9a065c06d0d4a1a5c23e805f16920f3c56a8ad70e0e0aa409381f301962b5402f870716920f3c03686970d4a0aa40f9848508fa0d2c5668ad70caa2ac42208041025219cc5a04129825201044cd898f083e1b9c5258029025d04a60948863167904a620f824d0aa22d02065c7bd15420c94310899b0082107c0168a4b0abe04a2036c031069609ac02f8b49079e2b3456a8ad7161e2c24605870700da032c0a68a4b040214fc5b5854506c61a7c3498725055207cc0948655155a2acc14d87630cbe266c4cb8385077a194450382bd09d2067459e860d0f0a1824357429b8caa15145b5853b14962d241e7842b02d2152c0038555116204bc4cd8503167904be366838505361d441de87b8825307cc5a483cf0f7a2a84192842b0c42266c4cb829b0dce05a402786cd167a1d443048129025e1eba1b1cad504d62d2456b8c0b11510cde04187fa84031c1c5a4826b0e5e161c2b8414d8e0e2d24135814d0e5e161c2b8414d81962b543838b49159a00c41a5826b00be2c441e78ad7161e2c246058575021208040938725029a0ef41db82a903e60464020841f13361d8c1988aa111922ab42fe85b50bc219443e881ff09d2001c19b84d6829b2b545a485750196017c383814d083619f432a88b8866f15342a542a996921fbc3c68ab10f7905361618b4081972d2456b80cb027e2d043398551110601b41a5826b029a043c19b82910e4a1c6c4cd888316922cf42128503049a05a411b414d96922d043398b110aa20d2c02f83cf15ae1c1c59e842505521a7c38d872502920b343d481f3029a0f7417d87cf11590536113853d045e053422587bb0f5a15340008189111a025c2dc42a9969219cc2a8834b04d60cdc3b383dd0b1a0eac3e787a902310a4634f8474821f039c12640cb910e212c036834b04d6017c5a483cf159a2b5456b87070522266c3b185750f5210ac065826b0e5e15c2065c10f154219541f7812707d215c43108725019601040b481290f7204541de8458852301b402f8b4916220f3c56a8c0b0e0e130c397869f0d260dd4416837b0522265c4cc877d0f5210fc1b18b3d03e6051c149895d029a0aa426043758e0e01e41ba884916790dd659e8ad500be)) (q (ReplayFast.packedGroup 6 0x36dc01f8a771ebe2a045418ad316922c4401b8b45079e3a540038ee50e0e026c029809f08fe100408a84c51681014e787824300a6182428588431cfe169427782d5072a20840dc84b31b96108426f805c81372cf45408a8300a22b4c5a48b11006e2d141e787070c12142c0338119114e014a02ec14f11160db2029c05102322cf45418a810c122b4c4cd8b49006e2d141e78a35082e2d02012c037168a2d240128469075100965698b3d00a6266c296870716222d2401b805100620d2c05180af168a0f3c17d802515a600c436c80a313360d2c0578a81006e2d14524805d08920fec096826901362cfc29386eb168100962dc8121004a0cfa02ec99b1492146c224405380620d2c05180af15a62cf45418051006e2d241d982fb00ba2cf4018834b014602bc5a483b305f6302c08e81530f9a014a02ec563022a0cfc2bd812d01962cfc0a9874b023214b42d984731492018c22483cb1681014e1908680807f00dc0188051168a0fb45888b490cce2d043e78523079e2cf438383c101720e2401f81e502320274569834b1536014c1148863146a16842ee82f310420e8c38f8579064e0e72029ca831502182459e40519682148c38382ce807f2d141e7882902d500de3838b41007e00dc29182ce806f2c4401f80530062014467a80371ace047c0768d7d0ebe2cfc4c789d3000e302c1ef8773156e1df46db8151029e03c42bf80231e1e12fc5a08b49161e2c243838e7f15e618dc4fb8aef147e1c4c1c588bb0e1606cc0fc81b106ee052c02f405380a233d401b8d67023e03b45888d7d0ebe2cfc4c78773156e1df401889d3000e302c1ef8db702a2053c078857f007e0c7c78784bf16823b945a48b0f16121c1c76780530c6e2bbc7af8713071622ec0d981f90362071c6e5839f0206136c73f84a880a303b45888031023e00dc59f898f13a60f747878db71ace05440a7834b000e3b9460584dd14c60df4224848f1bee35f40a983df0216074c449857f02fe13cc028898f089227da028c05d00a6063c73f8dcb03de014201fc0ed006200dc59f89d307ba2d041a58c0b035a03cc05186d9007e372c12f88fd06de023c115818f057a1a6c0ce8001167a1eec5418414807f00c407980a316220a740d68df701da263c7878db7006e359c0a8814f023e0d2c0038ee51ee2302c59e8cf309ba298c078857f02fe151c27989d3089214b424786f30b6635f40a98cdf05fe0f7c22d87c311261fa426d881f115e0c543a0834d007e044423b41b78de60dc2079c1ad1bee03b478780311b6e00dc6b38151029e2cfc5a0811f0696001c5888ee51692302c7678053094206dc0c78d7d1b96074c085819501e605fc2a3808509b639fc02841b781da274c0d68df700ba2a0c54087bb1679017601b8b3f01da263c08f88a513a618dc605800700a63d7c7678f0f006236dc6b38151029e2d045888ee5161e2c2419881091afa39fc1c5871303a6042c0dc8439036615fc3da81ef00ba372c12f840b0fda10c20d6c0ed10922cf20cac14f0afe21843f28774831f097c1d040f3888a10e42a381ad049d03b659e853101de00dc59f8b41023e0d2c0038b49161e2c246058707098a0cb4079801f0332069c301877101da2d240798603006206645a084c51816001c08f8037167e014c29880ef06960fc42ed8097057a1b744e982b10eaa04842918413081903b64c789d314c60ac4076898f00620d2c0968269012e0af4050810915062a040c6811681db10d434d80ed023a119405280630c5a054c3b983df0efa2adc577842d07a210cc33f866b0a6e1f1c2f5895b07a5014e53b84970926276c02940f3931e00dc59f818f023e1dcc55b81d116822c443838031036e024c0e5804102320b3c5a483c704d2065423f842f01820d2c5878b091816274c08482bd0b321af426b850d01e507460db8269032a2d0401b847f085e03040c78b3f023e2c3c5848c0b13361dcc55b89d30a3603ce375888712ba1fe415680f302cd072e0ca853101de0d2c36f8120836f06545a4832d168213141a586df01d906560c78b49065a2d042628531006e2cfc38380a3013a025c767831b07e210d444680ff023a00e4194811919e60b3c1db819511061a1c0db86df19bd06de0188db7006e359c0a8814f01e215fc7498b3f023e001c5888ee5161e2c242d387551ebe2bbc73f83bf037214d426f8df7103e13cc3ed87590ab207144c782b90ee61e0455b8eed0fba0b5a0cac61d0159063e5a4832d1682131429880ef006e2cfc1a587070a462b4c167814d0316027404b81ca831716cc0768093023101467af8db70a8e111402e403f83ba14441d68051027100de01b80070f0500de5a08c0b031600fc5a08195167a17fc01b80eb0e0e063c0e6834b032e15bc2988225043a22ec08c86df0ef1062e4c789d3031506565a08b4918160654196898f13a6062a0cacb4118160654018856316822d24262811505be1c1c01f81cd0092194c0db859d0b7506de16784990add06564c789d30315063e0e682450add00fe4e9899b00762d045a484c5181601140c585010a36144c2ed83f10cee00fa0c5c18b02122a0c54087bb1679062e3298031039a15bc01d819b06962d242e584990c721c5436f8b3c807f2cf400a895d007d056e5a487c9107a0c2a0accb490a4a0b3a02fcf5f0fb63b9402f414d852e) (ReplayFast.packedGroup 6 0x21c3978b4500ea2cf4531826b01362d0c045804b11ae234c46a87f10eda19da025c72f04d601d404d8b430096274c5798606813f1d443fc867681370d2c17585568117206c043c26b010e275c4e982511691021e03a8b45131e021c52584491679022652e8480810f01d45a2898f010e29744e48339167a123c5a086b30d09021e0438b3d011201d45a2898f08e237dc135834b14c603943f987f706222a845538b4103ce1df45a484470a7a089c1b78b431b96022c2ba85e2811701d45a2898f14c603943f08471006209ac1a5808b1d9e1b2c39b80a3040601bc2d983b50231022e0188db700ea2d144c78a6301ca1f8466f87f30fee35f41ff85470966053c2bf84f306e61c6c392831116921bbc7b88aa715722d04550852f1dca11c4135834b1d263c3c0458075168a263c53180e50fc211c4022877900ea263c53180e50fe61fdc1888b490dde2d0455081e7113a12642b7408b967e116c3598883036a27442d5813d115e22c41e8899f1cfe291c0fa8eab0bae0e2c28287e908c23bb4221874108f20d3414c841d0d3e115416685ad01ee152c2db815681132ac44178b3f0caa0ccc0e68b40810f01d45a288491679020e469860680f333cc0df854706fe053c2bf8b3d0f6a06f43ae836119e61172019c0ef07ee00e40f1803280eb17ec5a440738c5e2d02038c03105be0762036c3eb0f39018617682e916850176299813a80b30cdc0cc85ce80a7022c06280d116a900fe5a5800702ed00de3a887f9067500b62bf83728033298c0a0874d19bd003e0f58b4b04ce00b43b287831686005c0078037168a006441c8b408033187c3128018806f0d2c25080b7168100b65a58af306962cf40168b45109629dc424873316821f545a1800707f900b6009800f169216243338b4b13a6169c2448b42804b2d2c469800713a60c3a00cc3ed13a62bcc53b801907c6001c5a1858109462d0200cc1eb001e004c397826e800f00fc0128f0f003200dc74a8b45000e2c447728b4918161c1c0188db700a601740168ecf0f123d7c02c826904be0cac2928dcb168235f433987ff02b20684679837f037e39fc03381950a8e0e543e7832905fe230c1b6405996822d2400380531816006402c80150efe1b7402e807500620d2c01f8037168a0f3c3838673062e2cf43e7868501ee0d5403440598032302c003877f0dba1e2402e8031069600dc5a28b490e0e01640408079012e149202cc053169200dc5a2803f00b2018414a8b4080b3006460580070efe1b743c4805d1692016404e809701ee045429281930b9d01660038053181600645a48037168a1dfc36e89d300ba2c4403a8031069600fc1e787070582015c036805900e201cc24f8857168101c6267864b00d20d5a036c053000e302c00c8b49006e2d143bf86dd00620d2c02e805705822c4403a803f079e1c1c268886901ee046429084ab09790186020845305262cf420f87f90d5d00b64e9803716822d14051801918161c1c2588061007e00dc5a08b45169219cc00c80071816009402983df167a1fe401880a306960f3c38389f7147602bc016406180620d2c5a482bb034e0c2a02ec037168a00445a04053806e2d1402980111681014e00387830032302c4e98109169200c41a58037168a1c1c029819900f215dc036852480a7274c01b8e95168a019c01f8037168a01c40738269012e014c767853f077611b4030405380620d2c15e839d007e2d245888037168a0f3c38380530b32168c1c281f300d2192c04d4053804a39fc01880531bee00fc7878037000e2c44772870700ba2d02038c053004a37dc018834b007e3c3c01b800716223b945a487070a4a01c401f8037168a2d24383809d168219cc3e782c280e3015c1d98ecf1cfe01745a040679cfe0e540dc84de80c319f41d3405d968a0e547af8db71d2a2d24339840b059e1f3c6798dcb06520bfc1bf805c80af158c360811480a72d0402b8037168a1c1c31583890c460f0430f871f169200fc029866700620d2c00c83cf000e302c3c189d3091604242fe81690f9e113c125854b0a92165417c832707321c5410e864b02c1015e01b81e5168a015c0434053817e033c1d1402d85260bcc0e7860b005a0cfc380403f93a600640038c0b07be00944cd8b3d0892224c018803f021201846db80531ebe3c3c01b8e95168a2c447728b0f161239fc1ca81b9148627b426f8efb09660db40a787db00ce0b7c59f8d67021615fc2798df712ba221c0b38aa112761552033cb49049a13145a04061806e0fb45a2405384d2099c01b824d168901460188b49034e0c2c0418089058900fe00c80070d8500963838b11169200dc5a283cf0aa6009403388a701ee2d045a2838102b5009601b870716822d145a4815f102a1dc200cc523006e2d1438380190ffe2d0200cc031069601445658ad316922c4401b8b45079e001c3838b3d0032046404e80250aa61f2423d809b073a158c08e8663013e01c403084ce804b00c401f8a7700a2006408c82d51b960bfc5888329004a3b3c59e81731b6e3d7c54180371d2a2d140038ee51e1e109473f8cdf072a06e425984df029e0db443087db0f6a151c029409f869613fc092409b80ca18f2029ccf3013100660298b3d15022a0c5a48037168a0f3c00c860903e6010420f86af082e2d02029c99b004a3b3c59e80310696))) (q (q (ReplayFast.packedGroup 6 0x1601585a9167e36446c78253106a20dc004824f078e019403c89d3003200145588a770d861cd4579814301e61d5c19287bd16861c1c4cd8997168a0dbc0d880a710ae113c142828903e60c2c2af8217066a0e140648188800b006403289d300f2002412783c7000a16a459f85af00a600c4015834b0f2a36446c7824904a6190c41a8837098a03dc1db80a900b60f1c05489d3131e18dc030898f13a6148c3d98aa1020a2ae42aa8ae90eaa0f8c5a18707036222ea030c2cd068e1f1202dcb4503e600442908b3d026613ac02d8b450ce60f1c3a487d70abe1bdc4cd8411018608740a4405b8f3a17444cd83e9049a043c29184490ac6025c524839d06e201843bd817b02fa0704183836f036202ec3aa87c713ea10da00cc07900ca002412783c700a616a459f8d911b1e094c41b809101ee006429182cd0f8a1bdc37280a90e91006641b80090b522cfc0158053049e019403c8d91012203dc4438df71106222409f85af106a0c6c0188d8f116a1e546be8db7021a09243218b3d19e606fc73f857f02fe13cc0f780190ce600c407984c513a60f1c002834b0022148409980ad0dfa224402d40ad96861f1c003875506a2109406d8001132e04f417d811510c627d404b8237073a1dec0308436803339fc4e980e31e1e2d14749898f0c6e1eec00c844900be291c0fe898504fe18a2054c4e5024502461a58a770d8604945a180eb01ce12845a2852504c101e63778009113a093a032cb4b0dde002444e824e80431d443fc82268013014c05480b5168600840188007131e0274029834b13a6128403289d300a622c40038d8f1b2216a459f88b50c862ba457782cb0e2600244b18b3c80cb2cf453184dd091e06dc0a9834300de1b1c3914021968a02d45a184c5004229dc0324021806213140158b45167a3a5405a8b43000e13bc6be8db7021a372c4308d911b1e092409881e90b522cfc010811b00a63c3c3ca8d67012200ac59e8d7d1b22363c12480530b5227a406d80d3025a036401884c51d2a2d1405a8dcb168604c40f484ef1e1e359c6db828f102e39fc0338cdf0022074c22b807904e61ebc08180c500be27d433d409193a639fc033801119e606fc3af85470f6a082414084491492337c139810300be07f452f87870fa602444c08a10815302a4250898f00622d2c135834b04a21b1c4eb8069068a2cf2054cb4500222d2c13584c50465019600882090d85014e2d48b3f006201d45a589d300ca036409680d301b62d2402982d5167a2d0c46b80c506ca2bbc065898f02be10d2029cb49098a019409680751696014c01585a9167e093c2d787b10152148c03b8b43102e2cf2054c381065a0c9432a80a880cb2d2403a8b4b0a62274c077834b106a131419680650042027459e804903160ac40af406580a600ac03a8b4b0b522cfc0328153065a13146c78d91116a09243218835049e16bc1db8381131e0c941988a9f0caa2ae4054865500ea03cc5a589d30a3a2d0c59e8007068600fc5318ae90dd615540ff85eb0a360c2423740a98a6204541f8803901590196029802b0b522cfc6c880d501ae04744cc80650eae225c5a484350126093c59e81170701019608e8b49098a058c01880a9169213142918999023a014c077834b0b522cfc3ca8d8f106e04ac08a8563012e10bc1ce80c100ca093c07b800501a201842a1807710ca0b3c13e810902221c1c21e883a82572d2400a811d0869014e03a8b4b00a616a459f888902a60d2c077818f16862a04143888304f6031454c8ae915de2cf4065c609019618b44fa8a4080a701d45a5802b069616a459f80ef031e2d0c0038883111209ec09f88871b1e0d0c059835107ca1c84000899704da1dcc067868d0d462ba402984c51691014e0198031069604ac6c7821b0efa16a459f82591b2200cc024824f07022ae445d82c7026a014a095c593022902a60158075169629dc2d48b3f156203bc1a588371b1e1b0c57980f3024a274c5a185f5064a2a843de875706de266c4cb828905ba1bac067850d015104965a588891106063c34385a71685048e1db8122823f1cac39084e70566152c37286cf025504461098219084d042610d8223084d03ce5a5826d04be0c640038b4281db07f4003818d167a261431484a481a319543e2406d8caa01b2067c21704421a32062c0070189032e6c88d8f14ca2092062c28707c100ae01589d3103500ae01581e50696033c0628b450056032a067cb43065e212c29440cb86922d22059cb4b000e02ca062c02b018a09045a440c587ba02fc5a5800701662a0c54087bb167902fe1ee826b113619da059c3e5007e1462015c0b30e661cbc5a5898f017e0f741a586250c56363c6c885a9167e22d432180c503ca0dbc01540c59686001c0628733131e13ec59e40c5818a1ccc3978b4b04da0f945418a810f762cf2062c33b03062cf453184dd091e11242f9815303fe2ba41a140b996960f8c1ef826d017102fe3978b4b13a502ce5a280b3178a2d146c88d8f0166189431587290e3e094c12c854d09162d52059c631168a02cc6c7862508060874204862b0e521c7c6c882530cb22d2437286d281731c1c00382da81670f3c5a4409b806236dc67981bf0a8e02cc0da85a908b5022e15a843a810f06d43e180b106bd012e5a0808b168a01d459e804b01aa035c4e987ba8097) (ReplayFast.packedGroup 6 0x2cfc5a4801f1d2a019c02b8ee5006236dc6b38151029e008467980f10afe2cf402a8b7500c6221c787840b1686372c003825d0696019401f80c10a8e0f847af852310961b743f78329005e00fc0458041167a25744cd8999020a081406483d70526029428f816d06e100be51b889306da35f4338875f0109008600d8b4500ae008400d840b168900865a1800704ba0f845a48673079e2cf42f78a35147604144fa80c8803f007459f801b168a031a00ecb41003a09745a1801b08162d1200ec01f00422d0402b801b168a00fc5a485230ce60f1400e40219682015c00d8b451686001c01f806507c22d2429186dd0ca6066c2e683b1098a00d4446401f96862d0400d840b168900765a081c900362d14425811b02320754329805706b6011402183b1003a003409680970202035400f83971695007e3a580bf024100760ea8191009e008200dc0571102263c0958b3d14c60ab4521801b04ba0d944ae80d1015204bc5a08791014e229200dc12b0036029c5a0401b8696212c5a18b41131e02fc0958b3d0ed204c407280ed1102006c5a48b43168222044c780bf02562cf43b4851d01da030c2928039034a0d4a00dc07716822d0c28e8b490dfa0cb400e801b003e06640d182e705920864112822308ca06ba00ecb4916862d040d886fd065a007401786550c9e150c11a827c805f00c41a9802f022600e41ac811082631a145a0412f8d0a2d02095c05706fa2cf2074c09701d20482084c0e7002a21a207ec10901fa0eb201ec031007900860228020822f1fc408b4129800e0d42082c0070209049607784a080bb1c8402e40af806202ba035c03100d5048e00185de823700c416a400b80160da2088c2630739043e31f83a50ffa095a086c0311b6e053c439410982720614001859e80b7016c5a540c5818a2d2a082c2811695001e0038b4a820705345a54101825e2d2a07ec00307b5038600180e081f3000c11940f38cde2d2a076c179169503961818b4a81c7000c12840d7800611aa068c7111695032e001881a8193205c5a540c18ed62d2a05fc799169502f63b08b4a81771d6c5a540b586aa2d2a056c6ab169502a62f98b4a813f0a1c5a5408b95022d2a039c8d51695018646b8b4a80af274c5a5404d94ee2d2a020ca83169500f609687cd07b2015a01ac03104d20b7a014c35b008a065c2b78653048a092a010c24d03b21b8a00ec5310519000e59e800306f2007404b8b410aa2223200ec00306f200c41a5826b0d8e0af40c982fb003a00c4363826b06960af40ce8029000600845a189990eb600d400180310d8e09ac1a582bd032604b42e08b40806b1d2c0a984151682051c3cf8770803b2d044e9804100e600c42248a490d8e0d2c135806910c6000c22386990d3e0072014c00300422d0c018834b0d8e2d043428011110600a43a5812d102e02941bc8056805300c41a58b41000600440108b430d8e00a40968817014a0de402b402996821a140c6800100520bec2628b488053274c020807300620d2c5a0826b0d0a00845a18883084a000c0c6800110c61b1c03484470d321a7c00ec34b16920b0c2628060800700845a18007015a01044e98073024e3c3c018834b04d600146fb86c7168a298c38682b1131e1eb445884a109ba123c05a806902a62d046be8685013e1dcc39286990d3e1df455b8ab9071600740f3874f0a7a227402685e3023205cc1468d67000600f4014803504721f4c0768147011500760568b45131e298c24784dd02a600c45a086850ee61df45a4870d013e1a7c34c8d7d0d8e01a43d68f0f107e217c32a8059088200742d9813702e60a340b7817102d221045aa842b03360a7c12d8d67095e00d2010cb41008201cc1a586850042063c25080c1168900864e9804100e60082030c129111900861b7834b04d61bd406080bb168a298c386898f091e027c01087f316921a7c34d81530362213a020cb410d0a221c02089d300c22d0c03a80c88083010436f876b168a03045a14041819600c45a087f90d8e0d2c1358075109621240348b45002201042918a8300b22d2433984c5017e223c0728293079e1bbc0fb8417075d01060188b4100ea21245a286c70ff20d2c135884b00d2274c5a485750fde07cc0548a65146a1abc4cd841f00821bbc16140a980622d040568685110e274c3fc871100ea001c46988a315d22d242628849168a0044363834b04d6212c034893b017a1e4411e855501f22a843ab899b095a215c446812f0526025c35b86af014202a2065c075168603264248b45168203061bc80110176223434d871903560a9205fc4c513361d2c2568154817b03f43ec40ad8e5e2d0405e81e5109602b41a040bd967a02f45318b4507da2d0459e80bd14c62d14336872f04d619dc07580e703ca1eaa05ec9d30e5e2d04135867701d6039c17a8b3d00e6027c2f38a348177039c18240b5948e1122059c03105aa03da056c075015a2d144e9872f017e2d02056c31d0e5e15f45a040a9833a0b62053c0a70cb62d0a053c07503ca0fd439980ef014e18fc4e980bd0165029e03a8b4a812318040b4828c8107121c08040798e722d2a032cb4b14ee00fa030caf3000e020a02dc1e503ce07340a18b3e80a70c5413b4005800a2d02015c03101e60f8c36e86ba80330c3429c4005800a2d22004c3c30f3a09942af854d0e91)) (q (ReplayFast.packedGroup 6 0x2c0068017012a004c0088031069601dc0108017168a0ec4000863f16821a141f6866d0016003459e8055146a112404a858500461f9c031818d108e009a010c2fb111a158c04b8237073a01bc1a7823e802f01545a18a9b0039004e5a28b410026005c0108b4880172d2459e87f70fe601545a1800b0dba01ac042400b801a2cf402a8b4100361d441a5802b088e1fcc0198449149637dc0188db71b9633cc3f08cdf007e13cc1bf800b038e39fc0f7802d1d9e1fdc04f8f5f1e1e2d0c003807900d6019404289ed13e23bec0178031069601a42b9863f0c6201640e1824a805f00bc59e8b4100361f8466f8df71b9635f404d402f830200bc05883231dca02b41c780530e8100ce02a80bd168500b65a084c50ea20d2c0158b3d0fc200c405186d9010214fc34085b3067e087c24e402b967a1fdc3f980551686001c136807880532d0c04840278196008e59e80551686034c05089f5017d00365a08b43000e01540068073167a0d2c298868516920cb4262804b011601043048027168a02ec531898f148227d4316818d00f2008c08b40279686001c02a800d0096010459e808b0c1201cc0278b490dba148c3f784c5065a1a141a5855300220f3c06b8049007a025c2ec8813031a059408b4023808e047406a40159ebe02b2006c00d065a2d22006c0a7004e00a4006802b16820d2c5a1806104da1a6c346836700621bac39587211afa015404286dd16920a2c26281151cfe035c07f80331d26033c2b7801508be118c01182a7023e1eda015cb4300ae01ac5a4811d022a13145a0402996822d1401380d71691009e5a4826d069600c404b839d01262d04013852300522d0c02a8b410d0a015c013808b031a2cf405d80971686015c0328b3d0696059408b4029968a154c1e7867300f61762013cb4300c200c46be809304da0d2c04b839d16821bac390872b0086003405380550d0a0a2c02b8065000e021401586dd01b20af401380fb0ee61df473f80151d26154c1e788a70af20fac40280f7089601b43ce86110b3208c43464027968a154c1e785d8802b2d0c0308df7006236dc679837f029e06fc37c84f3000a359c3af84390bee3dc40bf84db00aa02647af805700ca2cf42eb8709005a00a440981c519be02a401c8443018500365a08b49001a2d0c59e8a5f0fa6015c0328055000e10d408e815f00e201ac1c7898505c20212006c531168601fc59e84b701de0d2c04b80930b662d2407b8b4300c237dc0188db71b9633cc59e80a700fe12dc66f803f09e6025c23f80910a62003408484b5093a3b3c73f839106fe002c0ae81ef01de103c6b38027010e00bc136834b073a08dc04684cb099216cc0498491002a004c02e8f5f1ee2020c1a5853101de14840c580511681020e74985d7168235f437580390e5603040dd82a7038a110c04180a881a31c2401685050646118406840a7814e2d0206cc031069609a404b808081af008423d83a881ab03a408a40d18e8202a202ec6d50c9e0172065c0551686001c038807881930d2c01885c30b7a0af204fc04f00aa2d0c04f80db017d031e77280b480a70cf4230402980a6037c01440c58dfa2d22061c2f101060514767401b80362cf2060c429115e118200dc0030035010600180408117000c045401d8006007202dc00300b502e600180b88057000c015400f8006003a05fc003018901e60018078817b000c08240078006001a05dc003020502d6001836c80bf000c02f40b1800612a2056c003057102a6001820a814b000c2128b4a8143000c064409f8006067a04cc0030b4d025600180be8123000c3c14089800602f2042c0030ea901fe00180ba80ef000c3708b4a80eb000c056407380060f82038c003013d01ae001880c80cb000c03940618006097202bc00300c101560018056809b000c026404f80061d0a025c00307c90116525823e80870bdc18d40038196000c5a4403f86fe053c2bf88610162026201ccdcb1b6e116c6798b3d0fd202c41714035814213b200fc293003e2212004c1f30f9e002408c402f8302091a016c70906d500a6772831501b9006e3fc801a804b07d43d08246800701d413580e3090a000c1bc8b41004313144464003809600a46b38b45131e000c52482831679000e1358b4501c6275c4c780031496112459e4003806215d4010804b117e0a2c73f8df7000a3d7c36380d71d9e048c135834b168a0494034831b1d2604346db8cdf021615fc27987db0eb200b40018ee51e1e07d41918025063e05cc19482ab1df61c9437781270122173c0c980f900721934090829f0db6119c6798b55028204dc04a80e0805315d413580e309061b1c0cd807100d600a45a040259e1e15643a0850f01fa0f9c7b887f480070d2c5a285750246049436387250dde012c45f8127131e00940018274804b02245258091059a2d02010cb4510922cf200fcb4508a6202a00ec997020a036406981288037007400d8b4508162d0200ec12f003e2d0c12e800700ae0f8436e83190a4600945a4801d00362d1407785310fde00840f984190ef202d459e402180362d1400e8b49079e0fac2a982651681007e5a0801b168a00745a1825d000e015c1f086dd1692009418c852309f20f3c2a9815f098a0cb402485d8803b2d0400d8b450042018c59e801d14be01fc2058b42803b006c5a28395003a) (q (ReplayFast.packedGroup 5 0x35f41b7801307fe08ac7af857f039a13cc6b381ef0bee06040e980250646102c00a8e930e82175c25c80c101a229741c68b3d1d561f0403a8007003a000c079401d8b1e267c54f40198002002400d8017007600c46db80051bee2d046be836f07fe08ac21c81cd1ace074a00bcb410002102c5a2401380020dbc02d822a8017000400d80ef16820dbc11581df03c6002c5a4400f80020d2c0c7887e801b0004007801b023600241a58b4106de02dc0f28891030e03ac01d800d021e01f45a2400f801e02440d28b40801f2d04000804d009e006c0078055069602dc05c800c802300045a0801b06de00c408d834b014602bc12f823b001a08ac0f18677073a0b9402a808f0d360044000840b168100465a28b490dfa06c4292825501ea150459e80b3019a006415885b2801b015400480e70076003417d8b4503e60934426400d80121d440778a34801301545a4898f168a00243398b408017000428e80aa8013263c5a2800900022d2437e83cf03510026000800b00123b3c00d811b1ebe3a545a2899b00620abc6db8df7063600440008b45023607cc00640119cfe019c0f980110f9e2d02008c11909221f5c3ce8011103a217432786490ca6192c7878cf302ea359c66f837f01e20a8c0a0814f0afe1ed40eb85d71ee20342008c0010dd208b2006c001001a0dbc5a0400d8002266c00d8b45167a046c022825f069600dc19d80ef01d6039c36683c904ae2d02004c0010062097c1a580a3073a0b9411d830d02362d144cd80091681002e048800b034a2d02005c99b168a002c000825f069600c408d80c903e61712005c001013a0244062899b168200045a2803104be0dbc3e781a50e7a002c0f9855f0a9a0edc3ce810708a2193c2de878a8017000412f836f073500065a080131692131459e8b43001a0104052808b00221a1400580550e1a2d141a583cf0002266c421850b049a2f2c09680e7012e1044035818d006900060098523000200a40088b410bc6002c59e800d00aa1c3474a8e7f003637dc0188db71b9633cc5a18041014a337c01f84f30fb6022c5a2839500ce3d7c78787cf0652005c4cc80bd017e028401189fb0cf63b3c0634017801a006c6fb80311b6e372c6798b3d00022d0c0098041014a337c01f84f30022002c02a870d168a0e5474a80671cfe00a45a08f0f146a022400f805f0e1e13bc1ae40138002003459e800b00aa1c345a283951d2a019c01880291cfe3d7c00d8df71e1e33cc6db8b431b96021400e844900ee022444989ed19be3b9477d803f09e61f6c05a40119682003459e800b00aa1c345a2867316910006005800d167a01543868b451682) (ReplayFast.packedGroup 1 0x2006400b800d0012006c008803b001e2d241458f711cfe06e408d810d00163c3c02a8ecf006236dc0028df71682))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400084008201000000040000000000000000020008020000820000060000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400084008201000000040000000000000000020008020000820000060000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400084008201000000040000000000000000020008020000820000060000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [29, 30, 53, 59, 77, 87, 101, 174, 204, 213, 219, 230, 235, 250] 0x400084008201000000040000000000000000020008020000820000060000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ false
    have hv : Q7.OrbitH7.ext p d 14 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 15 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) :=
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
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
    exact (j4.mp hpred)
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 106 ≠ false
    have hv : Q7.OrbitH7.ext p d 106 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j10.mp hpred)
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
    exact (j8.mp hpred)
