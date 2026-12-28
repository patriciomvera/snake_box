import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1762ac4d83b)) (.fork (leaf 0x1b61742d84b) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1e6394718a3)) (.fork (leaf 0x2022043c841) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1e2344678c9)) (.fork (leaf 0xf61b43584b) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1da2f45682d) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ce35c638c3)) (.fork (leaf 0xea19431825) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1722644a889) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1c23646b899)) (.fork (leaf 0x1e61ec39833) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xbe15c0f817)) (.fork (leaf 0x1ea2d459895) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x2023045e8b9)) (.fork (leaf 0xfe17c2d857) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1ee39c53867)) (.fork (leaf 0x1a224447889) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1b235462895)) (.fork (leaf 0xe21bc3584f) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x2023c460881)) (.fork (leaf 0x1622bc56831) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1da3746684d)) (.fork (leaf 0x1ce1bc33847) (leaf 0x12589a))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1e638c59873)) (.fork (leaf 0x16e2bc53827) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1021e434859) (leaf 0x10e615266))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xea1cc32863)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 90 [89, 74, 122] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1822f45a8ad)) (.fork (leaf 0xfa1742d81d) (leaf 0x11a804))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1da39452865)) (.fork (leaf 0x15623c45883) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ae35469893)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1de2bc5582f) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1ca19422825) (leaf 0x123816))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1be3746d85b)) (.fork (leaf 0xf21dc33857) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x1722dc1c837)) (.fork (leaf 0x17e2e45b897) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1aa334628c3)) (.fork (leaf 0xe619c32863) (leaf 0xc4581300))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1aa2d44a893) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ee3646b857)) (.fork (leaf 0x1021c43786d) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x16e2d4598a3) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x19e31c4784f)) (.fork (leaf 0xf21a433829) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1762b4558a3) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ba3546685d)) (.fork (leaf 0x1f61ec3585b) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x1de39c578a7)) (leaf 0x1722d454839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x1b616c2581b) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1da394718c5)) (.fork (leaf 0x15224444809) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1e2344668c9)) (.fork (leaf 0xd618c2582b) (leaf 0xeadce252))) (.fork (.fork (leaf 0x10c14b) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1622bc5388f) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1b232463889)) (.fork (leaf 0xd219422825) (leaf 0x122814))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1c629451883) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1f23646a899)) (.fork (leaf 0xfa1d439855) (leaf 0x105e04262))) (.fork (.fork (leaf 0xea15429815) (leaf 0xee19c1b827)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1c631c61883)) (.fork (leaf 0x10aa13) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1e23a4738e5)) (.fork (leaf 0x13625449883) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xfe1bc3584f) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xc214427811) (leaf 0x5a034)) (.fork (leaf 0x1e22c457831) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xe21a433865) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1722c454889) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1c23746d8d5)) (.fork (leaf 0xfe1ec3986b) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0x1de33c5788f)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(bitC h 36 0 5 (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(conC h 4 (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x2b83703e0600ba1682a04c) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1de39c71867)) (.fork (leaf 0x11218d) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xfa1b43584d) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x2023fc7b8df)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1b633c6584b)) (.fork (leaf 0xee1bc34867) (leaf 0x124818))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1ee3cc71873)) (.fork (leaf 0x15e2a4538a3) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1f637c6d85b)) (.fork (leaf 0xfe1dc33837) (leaf 0x133836))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xde1ac2784b)) (.fork (leaf 0x1ee2dc53837) (leaf 0x1558fa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x19e324638c3)) (.fork (leaf 0xe619431823) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x1d239464869)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x1ae31c4b857)) (.fork (leaf 0xea1cc29833) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xb615429813) (leaf 0x15222414809)) (.fork (leaf 0x1e62d459893) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1d21e434865) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1f23dc798b7)) (.fork (leaf 0x17a2b45582d) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x2023846f8dd)) (.fork (leaf 0x1021fc3d85f) (leaf 0x13683c))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x17e2ec5b8b3)) (leaf 0x17a2ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(low h 46 [45, 48, 42, 38, 62, 110] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1b61ec2f85b) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x10d1e3)) (.fork (leaf 0x14624c41803) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1e234467891)) (.fork (leaf 0xf61bc3582b) (leaf 0x1298a2))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1101c7)) (.fork (leaf 0xda1a432825) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x10f1ed)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xba15429845) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1722d452895) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x19631461883)) (.fork (leaf 0xbe15c2781f) (leaf 0x11d88a))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1a228448889) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1aa3144a855)) (.fork (leaf 0xfe1bc35867) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x7)) (.fork (leaf 0x1822c457891) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x398370680ce18823026) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xae12423843) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1d22a453889) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xfa1ec3983b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x2023e440879)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(bitC h 48 1 0 (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(bitC h 53 1 1 (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x10e1bd)) (.fork (leaf 0xba1542681d) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1d239c71867)) (.fork (leaf 0x19a2b44688b) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1b635469853)) (.fork (leaf 0xfa1b435865) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x110a1f)) (.fork (leaf 0x17e2bc4782f) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1b6334658c3)) (.fork (leaf 0x390360680ca18822024) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1f63d479873)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1ba36c4d85b)) (.fork (leaf 0xee1cc33857) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xbe15c27847)) (.fork (leaf 0x1722dc53837) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ca334648c5)) (.fork (leaf 0xd619431843) (leaf 0xc658523e))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1d239c54869)) (.fork (leaf 0x10e195) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ae34c63897)) (.fork (leaf 0x1021c434831) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xae15429813) (leaf 0x14620c11803)) (.fork (leaf 0x1762d4598a3) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xe21a432829) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1762bc5588b) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1021f43d85d) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x17e2ec578ab)) (leaf 0x17e2f45d89b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(bitC h 29 1 0 (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xba16c2a84d) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1da3a472865)) (.fork (leaf 0x1922a444809) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1a233448851)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1de2bc558a7) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1d232462889)) (.fork (leaf 0x1ca1b432845) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1fe3bc678af)) (.fork (leaf 0x16a2a4528a3) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1101d9)) (.fork (leaf 0x1ea1d432855) (leaf 0x107607262))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x1622b41882d)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1021842e851) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1d239c72869)) (.fork (leaf 0x1a626c49883) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1be3646b857)) (.fork (leaf 0xde19c2782f) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xc214426849) (leaf 0x2102202402803004)) (.fork (leaf 0x1822c456891) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1a233c4784f)) (.fork (leaf 0x1d21a433865) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x15e2b4558a3) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xf61cc3583b) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1822e45a8a9) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 87 [85, 83, 119] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xc217c2d81f) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1ce38c53867)) (.fork (leaf 0x19e2bc4788b) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1e636c698c3)) (.fork (leaf 0xfa1b43284d) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x2023fc60881)) (.fork (leaf 0x1622bc568a9) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1da374688cd)) (.fork (leaf 0x1ce1dc34867) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x18a19422843) (leaf 0x1f63cc71873)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xee1cc2b853)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1ce35c648c7)) (.fork (leaf 0xe619c31843) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1e23b4668ad)) (.fork (leaf 0x13225c4a889) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1e61dc39853) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1e62dc598a3) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1e2344678cd)) (.fork (leaf 0x102169) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1da2f4588ad) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1e639c728e3)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x1da394668c5)) (leaf 0x1f62fc5d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1f62ec4d83b)) (.fork (leaf 0x1b617c2d853) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1e639c718a3)) (.fork (leaf 0x14622c41803) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1c234467891)) (.fork (leaf 0xde1ac3184b) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ce33c63847)) (.fork (leaf 0xea1b434865) (leaf 0x121892))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x3d83f0780ed1d43905606c)) (.fork (leaf 0x1b22844c889) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1f23646b899)) (.fork (leaf 0x1e61cc31833) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x4207c0e81b)) (.fork (leaf 0x17a2e45a895) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xbe16c2781f) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x16224446889) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1b23544a855)) (.fork (leaf 0xe21bc3384f) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x5)) (.fork (leaf 0x1e22c4578a9) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1622a453889) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xfa1ec3986b) (leaf 0x134838))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xf61cc35863)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(low h 118 [117, 120, 114, 126, 86, 54] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x17a2d45683d)) (.fork (leaf 0xc21742a81d) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1de3a4738e3)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xe21b43584d) (leaf 0x12b826))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1f636c5d87b)) (.fork (leaf 0x17e2bc5382f) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1b633c668cb)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1ee3d479873)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ba36c6589b)) (.fork (leaf 0xfe1dc39867) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xba15426845)) (.fork (leaf 0x17e2e45b837) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ca354628c3)) (.fork (leaf 0xce19431823) (leaf 0x11f80e))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1f23a473869)) (.fork (leaf 0x1aa2d44a815) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1be35c69897)) (.fork (leaf 0x1021c437851) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xae15429843) (leaf 0x11620c05803)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1be33c4784f)) (.fork (leaf 0x1d21a433829) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1762b45582b) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x102a03) (leaf 0x11462126a))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x1622bc568ab)) (leaf 0x1722d44c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 94 [90, 86, 30] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1822f45d8b5)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x108133) (leaf 0x1ca38c62865)) (.fork (leaf 0x15226444809) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1c234466891)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x12a824))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1622bc4782f) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1a232462889)) (.fork (leaf 0x1ca1a432825) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1de39c6786f)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1b23544c859)) (.fork (leaf 0xf21d432855) (leaf 0x106605262))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xde1ac1782b)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x1776e75cc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1c632c61883)) (.fork (leaf 0x1021842f851) (leaf 0x11e80c))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1d239c728c9)) (.fork (leaf 0x16625c49883) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xde1ac2782f) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x6a054)) (.fork (leaf 0x1e22c4568a9) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1be3446788f)) (.fork (leaf 0xd219c32849) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1d22e454889) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xfe1ec3583b) (leaf 0x11161b434))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1f22e45b899) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(bitC h 24 0 3 (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x10c15d) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1ce38c638a7)) (.fork (leaf 0x19e2444788b) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1e635c698c3)) (.fork (leaf 0xda1ac2682d) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ba344668c5)) (.fork (leaf 0xde1a433827) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1b634c6589b)) (.fork (leaf 0xee19c2b837) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1a233c2884f)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1ae33c648c7)) (.fork (leaf 0xd619c31843) (leaf 0x120810))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1e23b4728cd)) (.fork (leaf 0x10d197) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1e61d439833) (leaf 0x130830))) (.fork (.fork (leaf 0xe615429813) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1762dc59893) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1a233c668c9)) (.fork (leaf 0x1d21a432829) (leaf 0x128820))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x17a2c4568a5) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x2023846c8d1)) (.fork (leaf 0x1021fc3785f) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x1f63cc5d8b3)) (leaf 0x17e2ec5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(bitC h 45 0 5 (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x1b61ec2d853) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1da3a4728e3)) (.fork (leaf 0x18628c41803) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1a233c48851)) (.fork (leaf 0xf61ac3184b) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0x112a23)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x19231c62889)) (.fork (leaf 0xea1a432825) (leaf 0xced96242))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1e23bc678af)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1c23646a859)) (.fork (leaf 0xf21d439855) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x15a29416825)) (.fork (leaf 0x17a2d452895) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1c631461883)) (.fork (leaf 0x1be17c2b81f) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x340580a012223846010) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xde1ac3382f) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xe214427849) (leaf 0x4e01c)) (.fork (leaf 0x1e22c457891) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1722a452889) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xfa1ec3583b) (leaf 0x110619430))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0x2023fc4087f)) (.fork (leaf 0x1822e45b8a9) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(conC h 8 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1ba1742a81d) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x19a2b44680d) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1e635469893)) (.fork (leaf 0xda1ac3282d) (leaf 0xf15db256))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x2023f47a8bd)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1b633c658c3)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ea3cc69873)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1be36c6985b)) (.fork (leaf 0xee1cc2b837) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xee19c2b847)) (.fork (leaf 0x1ee2e45b837) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ca354668c5)) (.fork (leaf 0x1c61ac32863) (leaf 0xc758723e))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1ae2644b893) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1be35c4b857)) (.fork (leaf 0x1e61dc3a873) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xb615429843) (leaf 0x12222408809)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xf21a432849) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1da2b4558a5) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x11562326a))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x17a2ec5a8b3)) (leaf 0x1f62f45d8ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x17a2ec5a83d)) (.fork (leaf 0xba16c2a81d) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1d239462865)) (.fork (leaf 0x13623445883) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ae354698c3)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x17e2bc5582f) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1d234464889)) (.fork (leaf 0x1ca1d432845) (leaf 0xd259d338))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x2023c4778d1)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1f637c6e8db)) (.fork (leaf 0xf21dc39857) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x1aa324628c3)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1e23a4738a9)) (.fork (leaf 0x16a2644a893) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1b235c63857)) (.fork (leaf 0x10116f) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x2402803004003004)) (.fork (leaf 0x1622b448831) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1be33c6388f)) (.fork (leaf 0xe21a433829) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x15e2b45588b) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1f61ec3983b) (leaf 0x1358ba))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1ea3945a8a5)) (leaf 0x1822e45a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x118a2f)) (.fork (leaf 0xc217c2781f) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x1ee39c638a7)) (.fork (leaf 0x12223c46889) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1e636c69853)) (.fork (leaf 0xda1942682d) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x2023e478881)) (.fork (leaf 0x1622bc56891) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ba3446684d)) (.fork (leaf 0x1ce1dc37867) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1f63cc59873)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1f636c6585b)) (.fork (leaf 0x1021e43a869) (leaf 0x10de14266))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xd219c32863)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ce33c638c3)) (.fork (leaf 0xe61ac31843) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1722644b889) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1b235c6a859)) (.fork (leaf 0x1e61ec39863) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xba1540e815)) (.fork (leaf 0x1e62ec598a3) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1a233c66851)) (.fork (leaf 0xde1b43584b) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1da2b45282d) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ce394718a3)) (.fork (leaf 0x2022043e879) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x1de39c678c7)) (leaf 0x1762cc4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 21] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1f62ec5583b)) (.fork (leaf 0x1b61ec2e85b) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1e639c718c3)) (.fork (leaf 0x12622c41803) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1a233c64851)) (.fork (leaf 0xf61bc35863) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ce35c678c7)) (.fork (leaf 0xca18c22825) (leaf 0x121812))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1da3345686d)) (.fork (leaf 0x1b22644a889) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1b235c64859)) (.fork (leaf 0xe618c29833) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xee15c1b817)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x2023045e8b1)) (.fork (leaf 0xbe16c2b81f) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x14224446889) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1b235462855)) (.fork (leaf 0xe21bc3582f) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x20238460881)) (.fork (leaf 0x1822c4578a9) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ba3344684d)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x15229c52889) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xde1ac33863)) (.fork (leaf 0x1822e45b8b5) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1ba1742d81d) (leaf 0xb4561234))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x15626c45883) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1b6354698c3)) (.fork (leaf 0xe21b435865) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x17e2bc5388f) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x19e334658c3)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x123896))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x16a2b4548a5) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1ba36c6989b)) (.fork (leaf 0xf21dc2b837) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x20230440841)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ca334628c3)) (.fork (leaf 0xce19431843) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1b235c4b857)) (.fork (leaf 0x1021c437869) (leaf 0x12f82e))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x16e2d459893) (leaf 0x14d8ea))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1de37c6784f)) (.fork (leaf 0x1d21a433849) (leaf 0x12789e))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1762b45588b) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1f61ec3583b) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x1ee39c5b8a7)) (leaf 0x1f22e45a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1b61ec2d81b) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x2642c81d0360680cc11012) (leaf 0x1da39471865)) (.fork (leaf 0x19224444809) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1a233464851)) (.fork (leaf 0xf61ac2582b) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xa213425845) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x17e2c45782f) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1d232463889)) (.fork (leaf 0x1ca1a432845) (leaf 0x122894))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1de39c678af)) (.fork (leaf 0x1c629c51883) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1f23646a859)) (.fork (leaf 0xea1cc32855) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xda1ac1682b)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1a632c61883)) (.fork (leaf 0x1021842f85d) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1f23a4738e5)) (.fork (leaf 0x13625c49883) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xfe1bc3582f) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x5d03a)) (.fork (leaf 0x1822c4568a9) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1be344678c7)) (.fork (leaf 0xf21a433865) (leaf 0x12689c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1d22c454889) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1c23746d8cd)) (.fork (leaf 0xfe1ec3585b) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x1ea3545a895)) (.fork (leaf 0x1722dc54839) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(low h 25 [26, 27, 29, 17, 9, 89] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x10615d) (leaf 0xb8569236))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1ee39c71867)) (.fork (leaf 0x15e2444788b) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1b635c69893)) (.fork (leaf 0xfa1b43582d) (leaf 0x12c828))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x19a32c4684d)) (.fork (leaf 0xde1a433847) (leaf 0x124898))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1ee3cc69873)) (.fork (leaf 0x16e2bc548a7) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1be36c4d85b)) (.fork (leaf 0xfe1dc2b837) (leaf 0x10c611266))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1ee2dc4b837) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ce324638c3)) (.fork (leaf 0xe61ac33863) (leaf 0xc8589310))) (.fork (.fork (leaf 0x10613d) (leaf 0x1d239454869)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1e61d439853) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xe615429843) (leaf 0x19222424809)) (.fork (leaf 0x1762dc598a3) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1d21a432849) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1da2b45582d) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x2023846f8d1)) (.fork (leaf 0x1021fc3d83f) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x1ee3cc5b8b3)) (leaf 0x1f62f45d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(bitC h 45 0 2 (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 91 [75, 123, 27] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(bitC h 29 0 2 (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x1b616c2984b) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x10f1e3)) (.fork (leaf 0x18624c41803) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1e234467851)) (.fork (leaf 0xde1ac2582b) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1ee39c5b877)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1181c7)) (.fork (leaf 0x1ca1b434865) (leaf 0xce595242))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1c23646a899)) (.fork (leaf 0xf21d439865) (leaf 0x131832))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xda19416825)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1a631461883)) (.fork (leaf 0xfe17c2b81f) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1a22c448889) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xde1ac3384f) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x87)) (.fork (leaf 0x1822c457831) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1622a452889) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xfa1ec3585b) (leaf 0x110619268))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x2023f44087d)) (.fork (leaf 0x1722dc5a839) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(bitC h 48 1 1 (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(bitC h 34 1 5 (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xfa1742a81d) (leaf 0xb6565234))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1de3a4738c7)) (.fork (leaf 0x19a2b44888d) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1e6354698c3)) (.fork (leaf 0xda1ac3284d) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1de2bc4782f) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1b63346588b)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1ea3cc71873)) (.fork (leaf 0x16a2b452825) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1be36c6989b)) (.fork (leaf 0xee1cc33837) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xde19c27847)) (.fork (leaf 0x1ee2e45b897) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ca354648c5)) (.fork (leaf 0xd619431823) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1e23a4728c9)) (.fork (leaf 0x16e2644b893) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ee37c6b857)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x18620c21803)) (.fork (leaf 0x1762d459893) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1d21c434865) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1ea3545a875)) (.fork (leaf 0x1762bc5582b) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1021f43d83d) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x1722dc5a8b3)) (leaf 0x17a2ec5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xfa1742d855) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x11e23445883) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1fe3ec798db)) (.fork (leaf 0x17e2bc5588f) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1b234464889)) (.fork (leaf 0xea19422825) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1de33c5786f)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1be3746d8d3)) (.fork (leaf 0xf21dc39867) (leaf 0x132834))) (.fork (.fork (leaf 0xb215422815) (leaf 0x1622bc1882f)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x19a324628c3)) (.fork (leaf 0x1021842c821) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1e23a4738c9)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x1b235c63897)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xe214426849) (leaf 0x610a212422843084)) (.fork (leaf 0x1e22c456891) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x19e32c4784f)) (.fork (leaf 0xe21a433849) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1762bc568ab) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1ba36c6685d)) (.fork (leaf 0xf61cc2d83b) (leaf 0x13583a))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1da394568a5)) (leaf 0x1822e45a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x17e2dc5783f)) (.fork (leaf 0xc217c2b81f) (leaf 0xba56d236))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x19e2bc4780f) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1e636c69893)) (.fork (leaf 0xfa1b43282d) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x2023f478881)) (.fork (leaf 0x1822c4578ad) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ba3446688d)) (.fork (leaf 0x1ce1a433847) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1f63cc69873)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1f636c6589b)) (.fork (leaf 0x106a0b) (leaf 0x10d613424))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x20238440861)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ae33c638c3)) (.fork (leaf 0xe619c31823) (leaf 0xca58d240))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1422644b889) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1b235c6a899)) (.fork (leaf 0x1e61dc39833) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1e62dc59893) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1a233c66891)) (.fork (leaf 0xf61bc3686b) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x15a2944682d) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1ce394718c3)) (.fork (leaf 0x2022043f879) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x1be35c678c7)) (leaf 0x1762cc5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x1b617c2d84b) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x3c43a8730e41c630851062)) (.fork (leaf 0x18622c41803) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1c234467851)) (.fork (leaf 0xf61bc3584b) (leaf 0x129822))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x38c3986b0c818e30843046)) (.fork (leaf 0xda1a432845) (leaf 0xcd593242))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x10e1ed)) (.fork (leaf 0x1b22e44c889) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1b235c4c859)) (.fork (leaf 0x1e61cc29833) (leaf 0x103e00260))) (.fork (.fork (leaf 0xb215429815) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x18e31461883)) (.fork (leaf 0xfe17c2d81f) (leaf 0x11d80a))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1a224446889) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ba3544a855)) (.fork (leaf 0xe21bc3382f) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x85)) (.fork (leaf 0x1622bc54831) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x105145) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1722a453889) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xfa1ec3985b) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x2023c440871)) (.fork (leaf 0x1722dc5a899) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(low h 113 [114, 115, 117, 97, 81, 49] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x3783f0600bd1682b04e03c)) (.fork (leaf 0xc21742681d) (leaf 0xb5563234))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1d239c718c7)) (.fork (leaf 0x19a2444688b) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1b635469893)) (.fork (leaf 0xe21b43582d) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x10ea1b)) (.fork (leaf 0x15e29c4782f) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x19e3346588b)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1f63d4798e3)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1f63746d85b)) (.fork (leaf 0xfe1dc39857) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xea1942a845)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1aa334648c5)) (.fork (leaf 0xe61ac32863) (leaf 0x11f88e))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1d239c64869)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ee35c698c7)) (.fork (leaf 0x1021c434851) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x12620c09803)) (.fork (leaf 0x16e2d459833) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xe21a432849) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1762bc558a3) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x104a07) (leaf 0x114621440))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x17a2ec568ab)) (leaf 0x1f22e45a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1822f45d8ad)) (.fork (leaf 0xc21742d81d) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1ca38c52865)) (.fork (leaf 0x19226444809) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1e234466891)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xba13425845) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x15e2ac5388f) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1b232462889)) (.fork (leaf 0x1ca1d436865) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1de39c5786f)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0xfa1d432855) (leaf 0x106e06262))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xf61ac1d82b)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1c634c61883)) (.fork (leaf 0x1021842e859) (leaf 0x11e88c))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1d239c728a9)) (.fork (leaf 0x1a625c49883) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1be3646b897)) (.fork (leaf 0xfe1bc3382f) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x73066)) (.fork (leaf 0x1622b454831) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1be3446784f)) (.fork (leaf 0xd219c32829) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xf61cc3585b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1722dc4c839) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x17e2ec5783f)) (.fork (leaf 0xc217c2d857) (leaf 0xb956b236))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1ce38c63867)) (.fork (leaf 0x19e2bc4888f) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1e635c69893)) (.fork (leaf 0xe21b43282d) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x2023fc78881)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1a23346288d)) (.fork (leaf 0x1ce1bc34867) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1f63cc718b3)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1f636c6985b)) (.fork (leaf 0x1ee1dc33857) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xb215c2a853)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x185703604)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1ce33c648c7)) (.fork (leaf 0xd619c31823) (leaf 0x120890))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1e23b4728ad)) (.fork (leaf 0x117197) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1e61ec3b873) (leaf 0x1308b0))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xba1340e80d)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1c2344678cd)) (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0x1288a0))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1622b45282d) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1021fc3783f) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x1ba354668c5)) (leaf 0x17e2ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x1b61ec2d84b) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1d239471865)) (.fork (leaf 0x13224444809) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1c2344668c9)) (.fork (leaf 0xf61ac3182b) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x10314b) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1622bc5588f) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x1a232463889)) (.fork (leaf 0x1ca1d434865) (leaf 0xcf597242))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x15629451883) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1b235464859)) (.fork (leaf 0xfa1d439865) (leaf 0x105603262))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xde19c17827)) (.fork (leaf 0x1ea2f45a8a5) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x19631c61883)) (.fork (leaf 0xfe17c2781f) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x12e25449883) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1de1bc35867) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x5602c)) (.fork (leaf 0x1622bc48831) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1d22a452889) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x1da3345688d)) (.fork (leaf 0x1822e45b899) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(bitC h 36 0 1 (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 90 [94, 82, 122] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1822fc5b8af)) (.fork (leaf 0xfa1742681d) (leaf 0x11b806))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1d239c638a7)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1b635c698c3)) (.fork (leaf 0x1da1b435865) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1b633c6588b)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1f63dc79873)) (.fork (leaf 0x1111a5) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1f637c6d89b)) (.fork (leaf 0xfe1dc33857) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xda1ac2684b)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1aa33462845)) (.fork (leaf 0xe619431843) (leaf 0xc758730c))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ee35c63857)) (.fork (leaf 0x1e61ec3a873) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1322240c809)) (.fork (leaf 0x1e62d4598a3) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xf21a432829) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1da2f4568ab) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1021fc3d86f) (leaf 0x115623444))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x1ea3cc5a8b3)) (leaf 0x17a2ec5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xba16c2681d) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1d239452865)) (.fork (leaf 0x13623c45883) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x15e2ac4782f) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1d236464889)) (.fork (leaf 0x1ca1d432825) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x10210418821) (leaf 0x2023c4768b1)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1be3746d89b)) (.fork (leaf 0xf21dc39837) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xf61cc1d833)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x153876)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x1ca324628c3)) (.fork (leaf 0xd619c32863) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1e23a473869)) (.fork (leaf 0x1aa2644a893) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ee3646b897)) (.fork (leaf 0x108a0f) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xc214426811) (leaf 0x640a813024043084)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1de33c6384f)) (.fork (leaf 0xf21a433849) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x15e2b45582b) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xf61ac2d83b) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x17e2dc578a7)) (leaf 0x1f22e45a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x2023045f8b1)) (.fork (leaf 0xbe16c2b84f) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1ee39c63867)) (.fork (leaf 0x16224447889) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1aa34c4a855)) (.fork (leaf 0xe21bc35867) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x2023c470881)) (.fork (leaf 0x1e22c4578ad) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1da3446684d)) (.fork (leaf 0xde19c23827) (leaf 0x12581a))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1e638c69873)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1021e43a859) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xda1ac32863)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x19e31c61847)) (.fork (leaf 0xe61ac31823) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1da394668ad)) (.fork (leaf 0x1b22644b889) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1e61ec39853) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1e62ec59893) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1c2344678c9)) (.fork (leaf 0xda1ac3184b) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x17a2b44682d) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1e6394718c3)) (.fork (leaf 0x2022043c861) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x1a233c668cb)) (leaf 0x1f62ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3b7a187cf531eaa299c534817c861b0a2408f42ff96fe046217cceb11d890bde78c819d1e350bc67d182f082c32d5c43e816105d10bce43b817c834b06947d642f1834a3eaa171c2e316a90bbe5298a5116c50bb636c86bb05510bae57b8aed16c50ba65248b5685cf2d5c5228c1314910b963b4869485c70ecc5d383b485c31cec39f8b6285bf3e5c2cc8f9885bb23c45e888ee834b3e9c0d28fa885b71afc52142d98efe1df40bc42d785222b0a16acaff0d7e1ed2169c77b0ef205e2167c8a505710b363968be50e5d0b2647b88f916c50b1e4428b56858b12a45d384aa857b23a45ff88e6857324c44f489cc856b1ddc57f87b4856724e40bc41f188da07c2158c08b0cca2d52143c2fd050d0abe56e8b5485572c043da42a983061dbc34e8694854f2b7456242a58d761cb2151c157053f0fa41f2817a853b2c5456b8a81165d0a6e0048b1b151e2bdc59a429995a62bb4149429791d62ff4477429595ba2b841d74293959630345634291940628140bc428f91f623d40be428785f205da043c0870f2509ee35d8a050d2909e639b8be10e6109de3328b4d020209d6091812502f509ce1c0837f02ed059e5aa894b02ce253a138c08501f109a65a68429011603e2132c37506e605da12fcfc91fb106c60d88e2884b706c471342598362389212bc1b11c4509560d88e208223044469f4253822234f2128c1111a75092e0888d38848b044469b41a9835234c211fc1a91a5d08f60d48d2c847706a46954239835234a20d5c1ab1a2508d60d58d10846706ac687422f83563432115c1ab1a1508960f48cba844707a465c422183d232da10ec1e9196908560dd8c98839f073c6444213839e321a0e8c1d118f507ae0e88c78836731ac0f581b318b908460f58c5883f72d1c33341f3938a300c4e441f196ae2bf44418a4283df028c0f6c4490229074e49889e9138506fe39b8bd10e6906f60c08661124e196a0dace3b110a38f20d8ce1d0002387a016c115005a046a0d7c085010106ae68381831a1106a669286c11a4d048668a8b8d1a2d0446699819b1a69002e0058ce319e5002e0f6811103d232f40eb8caf03a6327c0e78c8f024206ac0d781b1036a06a40058fd71faa307a005c00b185906a60d48c3a836b06f462241b1836a314a0d7c1b118c506ae0d58c72824306fc640411183d2075c0dd81cf03a2333c6688cbf198232ec6558cad1942326c6448c7b022206cc0d78c5b18ba315c625812118910446635811118c907b66698ce083d707ac623817f189107ae0d78c4a83d332c40ca8cb283af06ec0e98c9c8377075c0f481bb036606bc6368c6f18ce316c62e8c571896044c62441e983a231f20ebc1cf1915074e0e981d1037e31fa0e9c1cf1919074663a800318ed073e6418181190906fe0d581bb18e106ae0d881ab18c106c60da81b118a106d60de81b5188506f60de81bf1faa3f4c60e41bf801630aa0dec1a9187106ee0d581b318bd06ae0d881ab189d06c60da81b1188106d60da81bb1fa63f4460d41bb801630a20dac1a9186d06ce0d581af189906ae0d881ab187d06c60d881b31fa23f3c60c41b38016309a0d8c1a9186906be0d58c3d035e06c47e68fcb182906c60058c22835f06a461841ab835606bc7e78fcd182d06be0058c24835730cc0d4cb49185d002e5a28c20801300245e6800a834f00245e5800a834b00245e4800a834700245e3800a833b00245dd800a800f00245d1800a800b00145b98006833700145b88006832b00145b78006800700145b68006800300045b58002830700045b48002830300045b3800282ff00045b2800282fb2d2c5a38b5e82f72d245a28b5c82f32d1c5a58b5a82ef2d145a48b5882eb002c5a1800882e7002c59f800882e3002c59c800882df2c44005416d93e6002a0b5c9f10015059e44b800682cb224c003416390a2000a0b0c84d00050576421800a82b71b5400341558da6001a0a5c6d1000d05263678006828f1b2400341458d8e001a0a1c68f000505063408006827b19fc00341378cfa001a09ac679000d04c632b8002825f18fc003412d8c46000a090c61d0005044e30d8002821f001c30b8004821b001c30980048217001c30880048213001c307800481ef000c306800081eb000c305800081df000c304800081db000c303800081bb000c302800081b7000c301800081ab17dc00440cf8b820022064c5bd001102de2b48008816b159c00440b38ac60022058c561001102be1768004815b0bac00240ab85d20012054c2e70009029e172800481270b8c002409185be0012047c2db00090236154800080ff0a94000407d8546000203dc29b001101e614c800880ef0a4c004407583060012038c17f000901be0bd800480db05e4002406b82ee0012034c1750009019e0a2800080cb050c000406382820002030c0b70009017e058800480bb02bc002405b815a001202cc07b0001013603c8000809301d4000404780e20012022c06d000900f60358004806301a4002402f80ca0012016c063000900ae0308004805300c40004027805a0002012c0270001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x3ecc11241a59f4a069216fcf9505bd11d67c982de87973e441e543bf9f1e0f2a18acf6d06290e3e7b58314870f3da41c743819ece0e3a1bbcf6506ed0d86785836084b73c2412d42f79e0e0bdc1c08f1285ef0bdc78f42579c72095a128ce3704a1092e71a824a870738c411e41b584aa0e0c1c38e2f036a38fa1c3c3871c990e0e1c18e5a836337fc0d8423b9bfa08ea117cdfb045d0e2e6fb821c84ab11cc12a838b1bea0efc702438b8716384a239cddf08df3724232cdb308c7367c230cd8f08bf35e4122cd65047306646a9422b99f608420ccc37f0332091411c8d1919f208aa0ccc1991a890dfe672837b998633520f5cc5703d5097e62a81ea844b097c112837b1f7d08961128fc684bf097c1bf837b1f790dfe1128fc4862b0c547c0837f1eed0c5618a8f8a871f0e3c7bf837f1ee90e3e18a8f8886ef0ddc7be837f1ee50dde18a8f8686c30d841c08f1686c30bdc791425b84b60e0478a425b85ee3c8212cc25907023c4212cc2f71e39095e12b8259036a391a12cc3871ca9095e1c18e6284a3094412b81b51c89095e1c38e5284a30e0c730424b849609440da8e4284a30e1c728424b8706397a11ec23d049606d4720424b870e393a11ec3831cb906c60d8823d077e383211ec38b1c3508ee12d823b077e382a11dc38b1c3108be12c822f077e3822117c38b1c2d087612b821d077e381a10ec38b1c29084e109825103a2347411e421383323522108c211049608ec1178d1a842306646a341eb843a0d841bb821303d608441c7445d80862d3222dcf7907463dea22cca010d421dbc1504457800222b443e8858872f2b6c5708add072e12b21adc00106b511560c080bb013a020210acadb04290d0e029863b06850c660c1831888a70604050808088a306040428369010109ee0c1827a837b1a243b581bc889f0f7c5c083d885ff2d443cd8bd30f31024e04980ad09510bb617f811c832b281417640b9832a02e2223c79716a111063ca8b50887b1e6c5a843af875e2d5221cc00110b110d60d18aa0886729345ab4431948e2d5a217ca4316ad109e5258b568847069c2f640fd81fa2d3220dc95116a9105e4a68b54853727b414d42ad80020ab2206c0a5169619ca202c94f16a905360c1814c875b0eb45aa43b187622d521d9c3b316a90ede1db8b54833b067422e43b5876a2d52201c181010104060808b4c81f303e45a640fb81f62d3207fc0ff169900ce0bf803287fb068c2b54073800601ca150c1830d29001e00382a087f7069c59742338f262d42110c1810cb5074611981d119fe33dc67a812b169907461108b4d19a6335c0e88cbf018633021fac28104b90fc64048be910190c06180830502ed034e06b80d302ed0fb64e18c0113910e9628e851b164a2ecc1d243e18512014c08a43d39aea1d046bb43d188d605da004c0090baa17e21e7c17f114e18e431243cd8a3a2ecc28d438f871e31a216fc2df1f390f2e16f8f9a84430884676437786ee32521b0c36119490f266e287cb1b8d0f1e3a781ff02fa00140bd43bf9c0620dc70043b99ba637145d08dc687573a3447e8e8e874b22c44e143a3952a2d5a1cbc2c116a90e564f289c28727107421682b303e50d66147835902f90e4606c85db04b9088e56b8ad316c5085656e8ae116aa0b04252420f8a3a2ebc28a41e9841e08340bb41d78d7e1cb20ddc4670a5612920d5c17f0c4906a65a8879b17ba1e5a090c6b70f8a1ee2088c1191702047a082c3e707c62d8206fc9c7180a270a005c121072204440d481cf1a4606ac1118215001606ec0eb81e91a0634146698105197e33d464880df1699041664c8cad072632fc67a810519410e4e65d8ca91972333466e8ce319dd085610a8cc919a6336a111ccd304463374678800b1a090e460cc8d4c824335846af8391024235421c8c1cf1a3e08fc12982358332352a0e7c2350722088467881cf0446337a1c8cd010442338c6754221839e334c66d41d1836633120e7c1b3042a332a0d9c22107220e4c0e781d1071e06ca1c9c377192d0e461b08ca6871f319431d8c668717383c0038e10870f39240028e4a8707395c4588e5887033c3c2268f0c86ff3dbc2978f7086f73ee40d38fba844b3f040048fc284470854666822506c2075c655421584460dec1bb821486f70d84654437799222d4464982b1169906666a081991a8506d60da8b5686e70acc0bc88ad13850dc65a88adb0d521e4a1b6c6bf10621ef21b0cca1014a328a1afce871d363a747468e8f1d022ed473c42b58d7e20c415a42d395962b3449c82d286bb06540bd435b85a20c04156435990ce233a1abc7c70f8a0a3a1a8c79916a10d3e3c88b508137026c0bd409187aa02441ed434d832614d40e1434b8a5a11a4252434988fe11f40bb434792962d521a2c59308ce16221a1ca930e590d067a98a591ea90cf64e58bd713990c1e183851a867714745d88516866f2d34001803b02fa040407d8b7d02cd0cd64f289ed16c50cce236851686632c8449d868913850ace49d82b2865f22a40bc4035806a2d32196c9391152271216fcf971f320b7c56f8b5486571f545b1432994b629845b143279af63642191cb570d7a0c72190c6db10210c7e4a98b54863b2d5c57f82910637291c5fe8a4a86331a7c34a43178a2a2efc28c43159f06068c7c243138502047a188cedd07d6)) (q (ReplayFast.packedGroup 6 0x168417b44778c1e11da1c1c59b0705092e2cd824a84a3166c128448b8b36122a109c60f0425074630781d0818b16a430780c4839f183c0e741b58b52183c2cd81b486f7183c2d4837a8c6716a4307823c86ff183c2d4837e8c63183c2d48238835f183c2d481ae8457183c2d4822a8367183c2d481b2848b183c2d482451b7511ee005847a896f116c25b42df88b60b7a23ac45b08e90e1e22d83868703116c1c044a38c22128a250c6110941096e2d0825a86c3168477f83608c5f1844795462d8c223cb2161c86f05862d52315c1c1007a071a313cb55058210641b183ae8b63112408d8119013e01540bb40ff84c6064c0e040fd81fe2dd407e441790fa16c2202c41717ee1012312c92b125a05e2311c0c102350b8e5aa8363053e0b8a158c2b116a1188657f86bf0f79187e5aa841d05c517965aa8eb50622179230ec8af0c3727a44e746199156185e4ea89c48bd3116c7a685e9096a11d41c0860d834a0efc178860c8c2b1edc5f587b48c27228c453817888f31d9c5a8400b8c1e11e40058d6303cd002e109800a8c233c942368f268c1f345468b81588b5307ac5a6459b8b3616a45aa45a18b422d32306cfb70449182e1e98d508c132afc559842e89bf077c26f46078b9215340bd460590b621cc21c412b99ee04ac67a416582ca109a301c41d082903ce07980eb075d180602a85ff806e00ca2fec87d02f105160a2872e81070254041416582ca10ba2fdc59d0bf3162c2c445f7832617d629685168be701d40bd4359851e0d622f8caff0ab516362c688ce8bdf021422a45ed8a462d822f5cf4d096a15a42f4cf5d1e823d1a2f3c5970845179675e8ed11dc9097e5a8844117b2111a0d9ccd3036507ae12f804303d517767368e808bb7061c2e145cf81fa00c407c45c996aa02241f482e283cf35d40f38d7687f33b741fc8ede8b8705ec26b803b0a9d170635a842702aa1cd22dfcf351e8d16f605181148b7708d4129412f83ae1afc09745b99aea1d3c6bb45b79b3a36922dac6b30f7a052c39a413d823a024413a41358f7e04f409a84048b63218421c4205840608140bb45af812e02e22d5c8eb17f623b22d4ce2b058638b22d2c2b702ed168678084cf1e05166e715886f1c59166613a80fa825f04bc39a45838f86160a1acc17d06b2219c2c6cbcf1199156e3e2855a827f00ec0bd413999ee33d409c813f02f5161e1508178829305241a845838f922d8a2bdced51dd1020e04184028af302cc5b04571851e05f443a88f08ad73d2c7ad4569896e0e040d283bf046a0bc412945678f8e05f22b2c7c70cde1eea0a3c15b028e1ef22b1c1930ac314b419d455f96aa21b4574834681b30364140811486432bac2cc8b54828308cc0a083508197206419040c7818e032c0bb41ab82f215140d5455d84160824266455b8d6e1ef22acc8190aaf1b6c40944eb8b2613aa2a7c1c3171607222a6cb55057e0f941db44c9851e1f44264454b8dd6064c4034549900e2f9c40645479526075a2a2c6e90dce05e229fc6eb0a2d14e60c781768a67110c060841486370c6c5ab45318dc61b840bc45258c5206aa18cc6e1063114860be828f10ee23c2177c9d313b20bba0fdcb55011607ea28fc8630871142e3df8be30f75141e430845689cb27ec27244fb8b32164c56444f98b5a16e456144f794aa295c0be44f190c6115a045c08b169913ae2cc8ac489cb219422b44e38a2e2e5428f43d188d20f42270caff16ad137e0ab81c689bb082c104817689b70adc15644d984c609bc406416982d2053226bc1df03c605ea26ac0d908861052269c5930b1100fe01f81e3038913462958332807300e40d08032899f10b44f08b54899b0c241858176899727fc500817889930b243e6828e898f3ba477583111da23acc75e44c596aa27541a344c38db62064407429d8dd21a2c40341a793b2069c411829c89832d340808b7d01f512fe29582f50a3512f604480fc89773ccc7a242599e523c1412c44b99dc23bca239ceb91da511be75c8ecc88cb3a4c75441b5836a39f21c5ce691cf90e0e1c5838288c7372c6f044619b96379a22fcda11b690f1e6d08dba847308e46c840c5818a35b212acd551ad908f60628d66843b35546b341b5836a087411e82551c6506d60da8e6a843b0dfc10e84731bf10dfe1bf846f1bc50dfe1bd84651b990dee12284631b6d091612284611b45091611c845f1b2508e60d782451af906be06282391ad106660c0801304ca06ba062c22b0332355a040c181018a0214102808086471d1c0fb83c685cb1b9c4fe81830d761a84172431581de03741914211964e19a20d9c1b319ce08441bf8cfc845706cc115837b19d10b7e18a82de871f0e3c16f4475862a11d225bc38f08e912d67a88f6089673d3c7b044b19ea23d7a257cf4f1ebd128e7978f3e89433cbc79e449f9dfa0d8224eced91ddd126e76d8eec89333b6477644979d623b1a24ace891d3d124e7458e9e891f3a2c750448b84ae39d20d8cded036112266f781b0890f370c6eb447f9b82375a23ecdc31bb111ee6cc8dac8017002c6c444798016361a0d9c4790366331a23cccc319b108967d8822484a73ebc112423f9f623ed211acfaf1f69073e0e78d708427073c6b7400b839e002c6b941d1842635620e7c479046a094c11f81d1039e348223cc2131ab911de1098d5a844b) (ReplayFast.packedGroup 6 0x2d52243cf57070d11f6243847d1b8a371c6de8ba11b610d861b084a284970d84250422f845e092a109c2131b05166e0e78d84894718b425142f78c5a3cea12bc2f71dc23bda128c2510b36095c73b46b184a239ca317c2511ce10bde17b862e84b73bec12d426f84de2d32336cbf50cd916be01085ae85a30c040bb83d105a117062e08b568d3f249434f4431864210c22bec3210af9180605e8600882f228c20b46af95b227e456245079246141a278c9fb09e119963b68b5080730bf401c4199801a06620c4c053031118a63148664806313d401846ad88d20d9415b835a880b10145aa46ab8ed21a7437082a089cb248c272425588ee095225ec4bd1699025e04b811a8d4f2bf45664117823a2e2408b46a595ba2b22351c76d15891a7e59080b28d370a1c34cc52b0a2d1a5e77c825a8d2b2b7456346938d420a82324c16502f911163b28648869f2d441a78232882b111420a40c381862d32348c11b16f2047224fc49f0941062605e81890bfd1a3e1a08b568d1b06bc318832703ce358a343c11b16f6047a342cee50d0718bc77a82f68d03201c33fc7750ee605e209cc021003e04e45a644b9861e2d5a1aace8d176a3a3a1a9c35306aa2d8212cc4b904b119f6224805702390cbe455832e86430c845a84191831a06440bb40fd81fa2d321a7cbeb069d02ae055817a8cf736c41e48db91b9d08ae5a68cd30455013602681768b5f09d42d746798d6a2a4c3978be90e650aae338877b055519de4998671044119ce590817905b21a2440345ed8a5217b21dccdd5077236c46dc461993aa249430c832d02f1136e1b385ad06890b46168836509b5185e49286168ccb1b741e740d181a2100a32cc2630385194614886508cab2d3415b85cf0981100e04f84028b9f02ec05e8176806313cc5ab817b14ce00c22becadd0861146e7748f5b1df23d2c12d82b18c5a3ce214ec0a30a11001e2ec8b25000e19cc0c1829d0565001e15885d9164a19cc0c185cf0a36175c2bf85770ade001c3398b250af9173e32d81788afb0fb422681f313d219741ed81190ca90ac628d857f0aee15f42b785d70bb22c940038b4d0ce6160449c832d13aa2d5421982c30b9e27fc33386590561146e34481830d1605e42bf85770ade001c28d86410b9e1992339c76d16a119b619689c511560b62335cba5076512fe2aa84be8cd31a2c34481788ccf2d5415f84328ccb1a2c344829116ad196656085d90cb22d4232fc115170a045a32ec9db13aa0eca080c68b02011966592864c8cab0294110464996022b3a321c2c7089d173e456843910f621fc227451b8d16060c3448179169a0b0c43084328a130f6c5d483d888672d541db8b7d07610ac60c7852d02a60b140a6806d02f618ac15883f088632d541608b5508520eda080c0ed01b6040214ec83105390ffe4ed89c486e32d5c2198be1086101ae05183da800f01ac0038b550bae2c944ea8b55124a07ca158c81d16a104661588b4c80ef14d403b4101903214c440440b38eda2b7456740798eee2bfc567407780820702035c00716aa060c345868902f22d5c14889250a0d019e028811c80c72b74119403d814a028c15a4031800605f2003c5d9164a17142e8856f0afa1604018852d00d61424033868b03061a240bc8b4d0c8222a41b88063023202cc003868d00f201dc1ff85ce800f2d443b6826b0c9e18ac08084c3007a001a059c0b3099613c45ab40b3895602cc082411982322d421b8c14d02a5019e03585090a5a176459285c50ba215f42c08067169a00ec28d40678c862d441f881fd103a019c3244007906e001a08cc063053e0dc403684aa80ef193c346807900ee040401581188c8b2b6c56746438eda2d421b9c1d313d222bc1b9451b83f22d443b6864507e101ae29685d9164a17142e8856f0afa1604035851303062d443b6851b03f219545a6803b0eda190a32ac1530299146e32a829f029a01b432684ab0a3619041b8464b8d1a193c07e46498caa05320fec76d10320fc20fcc1f903fa041228dc76d00ce20741f8406b8a36063a033c06700c618ac0e3806b053d13860bc8291110222a421c43718eda2b6c32c8acf09c10406346864f0201022e41b87bc806314b42ec8b250ade15f432e85d9164a17142e8856f0afa00c40c78b51169a00ec32281f903fa0412018c6490736022c0c78153094a0dc401883f10d1a192a32ec64907362d440c18655094a2b6c32c84e1159e0acc32dc831053919664fc8b568caf0a740bc4655829e0a7a329c9f90ca32bf45674031808a00c40e2464f824a2d32326c8310985192e5a6803b098209ac0a981c503fa0412324c76d16a1191e0ac81c48c8b206440e81c28c87018c41884c30389190634582b28c7f184c016809102f518f61d58e968c6b2bfc56146138246026408d405b81f2016c07d461186c6033421f860283ff35d46bb81f703fe05ea14ac2c10529183e0e0806f038517f657f82d28bd7049c0948b60815f02bc0bd4451814211422d4c19103810b5e57f82d6885b107421688a5067908ae095822a8b432a4c15285fd05790eb65aa83ad176e0eba1ffc9db089a0ffc4e6445b901e2f5c408423d8586184c21c423988b617aa0f5c60f1ac62d340f58cd3047a0c9c30582388ad3116c2b4438f88b60e3a24fc5a1093d096630885a104b10dde22d837685ef))) (q (q (ReplayFast.packedGroup 6 0x11821c8c20705020e423cac6bb08b11cee2f584c08ad712bc2b54327864e0f1a16fc38105bd185635f86148e631c3c14f4485890a1234331c1c716ea0712316c62d0ded0f2e13a8690832306441fa418d84c6063439842f18792373a099ccf7026633d216fc2df06ee06941e5823f05e208922f4c867131e0c7a2c5c4ad1716129a21fc9d113ca27321aec0a30e8a18ec1ae44218cc62654202435d87aa18fc163819b051e23b2067c53b0b1e033a14ec28304b9033e210826d0845032609381290e7609d2058c43f0b5a0de406080a30d9a0a74048833905da049c094827502ae032405885eb0b16033c253430f9ea63d5418784f509e60d720b4c18502d10f8627984ac86833d2c2f484b51e6a3cc41a083e08093012407c474983c21d223c9c2f71e951a4e3b086928f233d2c12d82b08f1b0b1c383473b82ae032231ec63d0e750fde740877e849f030c127880687df0fbc1fb8b608f1337a411d40ab808e02aa3c0cd7f0ded0c8e1918d768eff3a5c39d477b808219623bac5c304ea1d1a3b8c9d50cd207ca3b5c44d08120cf23b4c7531ea9034e06984028ecf0c9c6d34763864e117a04dc29f01351ade35b8a6906351d761e582f08eb739bc740475988be118a3abce970e763af23aac2eb159d170609785c085973b44342409b87be0f6c165809a845f37941174649864e369c6dc43e19eb60e04306438381460f821bfc37f070517062e086488ad715ac2b4475389e613d40bd474984d6070a349c6bd0d251d1e04c86908073014c05e8038888f111c220826f0d9105a6104816884e709cc0bb47458146197a3a1c837100d1d0613a868688cb1aec35541358f8e04d21c5c38b08c91cfe6e287cb1b8d107e1bc841f0a651ae635c82a08e7b0ca421a47378bd604422fccd630c6617e2243c4af0562121a1c3c3870c190fce76e83f31dbd17e6193860b08f1121e7a58f351eb63d1c243860c82972b745a84145829605122cfc59f0bf100d601a8736836b06d4232472782a603fa38cca5f14ca2d8a364c159038d1a363e387c50b0624040be427384e60d6a25dcb571e823d1c25d43bf877e0bc22c5c58b0b1e2d8211cc727047116ee39386c90b7511e623c87190d1917a639385e883d71c6423c81ea8ad31c9c2b444658d92119224bc6c9092d0be636482f8818b1c6406241b58e3211e40da437b8e3211e41bd46338e3218ca1bfc71908f20dfa318c71908f218c20d9c71903650c9e23c8326848b11e438c824488f711e423d400b88f2002c6cc8dae834b1c9c0d242f18e4e0bc239dc6c91d591ce623c8d968def11e46ca42ff8d923aba03dc69d02b21bdc03d81c0835306a417f4737809600ca2b3c7c50acd1b960a9814c85ff111c17f83210dc915e60af814c819312a42bc84a5019212a2306c72708ea1832368c3670da11186230822e8e63010439846a395b61a8a398c1530a7a07021dac6f9124a0ed2395cac918221b420e4c07500e20722394c9250d490d561aa8e788e4f2d5c7cf8b0b1f410ee66df83b882b7164c19084eb18262b220a4c15b029105a60a9816888f3362c23c8d8c8e4714d42714045808a05ea38ec8770e4513de1588f4a821f22b44578178821b043c08684f714ce14ac38e41bb858206ea29cc1970a71118e2318382810302841b480808e4b11bc12c47238c7223b2390c3dd17060f7a38ec5930582119c256471b8502064c13180bf0bb209720d7c71919c604ac0d7422b84561c6665f80c3198119d63178e848423084433a47178ed21dac0bc471588ce17642b1431f96aa275418f45198a6a14622d4c0370b511c4e021804111991c3e5a681250df91c363b683f08e1708bc6e78de48e130d940bb470787aa2edc1eb445d88ba2332380c70115851c160a984a48b3718ec02a88ec80bf0ebc02f83b6845f166c11743838b360e0a11dc59b047512262cd84888363166c0d841b58b3606d22cccb4d0c1e1662381cb5515ba0d1a380cbef15990aee5aa817b053e0aec1da4221823208843b88b508dff0f6c1ec844d058e23c211ccf4116ae0bdc7a58239096a3cd42b48f3106823d6a2c8c59108451bf65a6803b09811bee35c84588df30dac4948b54862f0c0c2aa83168def1a7432342a7924a0a9a379cb2112622b0a378c04101fd16de6e983b9079216da33fc8310cfe05e435c87be8ddf22bc31c88e68ddb2754452833c81971d7c418864d17ae032a2ddc59b1e822d5c1e38dcf1bca08bc7368e811d2e3ab475e8ed11dca1a0c17b8f4b096a117c23183830716119423782591e6e3d1c7ae838105be06942dd82f107960ddc25dcf571eb20d0479884ba80633d4c7aa8a69006119b6336877d0cd11b96252815886e72c8406e80db0d160dca36fc1bb0a561b7603884ac8d8b1ddc36246d984de08ca36bcb2100f11b5640a882d101d1b4e35e82a08da3128456146cf8642164c56546cd8146110c1ea459b9be609bc6f841cf8b36073c3658d6a839f073c6c146cb9aea35dc5cd8d628d933a94751836b12522d52018cf5300623d52363cb5115b608ca2b6c3210ada2b2a1ffc41d07fd1b1641886eb100d09c65a68177018e09c2300c1970c011b0e2e7819883cb07940f08b608d83177c0cf825c8d672d4456e876504bd00b6221802c8c5b354412a8d7f1b02079c6b1821c89472bfc3b2855b0ace1ef2250c36b124a) (ReplayFast.packedGroup 6 0x8d236cc87d0a3d1b0605281148c6b1ddc31a46b58eee2b0a022c54f0c1e0112355cafd0de51a9625083e508651a6e14f84328bcf0f6c22688e68a7714ec2f3465f91f22a3447644ed83e62734456866889cf2b7406a44a785b213e20eec4e709da17aa034c65f094e01bc03481dc8d1b1b74252467992361dca32fc07500da0772323c2910da517a649287a88b5f0be424c45a78c0205da2c7c6bd0d550a9e3b68b21054d15ce3b6856995ba0e822a8c76d0d4914fe41b845a87fb13a41fe451983ce1e02213c0570512109a285cf630701141e2d38b608953062c28c448590321c5c404445393aa0cbc3b5442788921d1220fc7991ea5106e6cd8da50f4e2d4220bca03082d0e865648c1315890e7e06082890146110c31f43999b9e08ea1c5c62f0f450d6e052850a869f20ac3de41ab808606aa19cc339124a02c219ccb510eee2d5c57f831596421ca20d7cb4d19a606ba17fc15901fd0b9e00d8019003a170a12fce9b05fd094e23183c916a104e609c87688467153c32386d8845b119c2b04225937226dc40341db88ce1a6a0ecce7907560e2a0a3cb5715fe1afc16a8621025e04dc0a341d591fe1a320e6cb4d106209bc1cc8bd7101d059617d841e828f109c0b2814702f9071618484690a2d06a66d88758834b04641a7419b962e206c4074155834a089208fc275023d02c60588b4c81ab0a4436b40b181622d5c0ec81db01aa0de4376844d0e8a197c05282b481ab052c058852d08ce138c0ec81db03aa07340c58b510eda03540b48add033616b45a883090aba133406380a108a608b408c815483371bb4226874481ab052c058852d08ce138c0ec81db16ae066c20380d50569066e376844d0cbe029415a41558f96097a0a4c309082207a436040d5814a197a064c157095201d40e240b181622d5c5a888a516422bf434f841b0c361a2c14840b196a22b743d584670a5a02c45a880c916ae1db435a837913aa2c842b981f3094a1a2c34481590522141c2c340c98162035406485ad16ae1ad45a6819b0746028c22180c10f62024413a82ed0c7619e40aa82e681932d5c35a8b510eda16b44ea83a30dda113405183d5058e2c8417381f3029205543f487eb037d02c65a88add16a21db40a587ab08ce0354058837916ae27542968b210ae607cc252868b0d12056414887b904f6141c3b840bb8e9e1cba058c5ad08ce14b41d180bb08ce14b42d680c90aa20cec1ad8539041616245a6858f016103265ab85ad08ce14b45a883a3114a2d34221806b0f62033c060839f08420a3c06440bb835215042a8833b06b614e410585fb0b122d342c785eb01760ce20d4c5ad13aa119c2968b51114a1bb4051844d07b60f5416381a90b26094c1d08b21094a27140ab85af053d06a645285e9084205f409ac28f0f5903565a88add16ae2d443af88310be203543d584670a5a04d42c9858b094a05641d18b5116ae06a4330848483532d443768b570ebe110411987c90f86206c19a8a5f164201e418a8a030ee1059e1258ed1095e15a209ac4670a5a2d440a583a316ae035441886bf13aa1d7c09a81670cc212120b3c6bf16a21d7c41889d502ce0d1c0be8861025e14fc37388b10cd20cf44e2863713ca27b458c87ed0e5e06a43a6858281ab2d341bc8b570f56119c29683a30296110c06080d50b26180c25283090616054c0bb8181090903560a587ab08ce2d445ab86bf0ebe20c44ea83a3026a03543308b570746121206ac6bf106214b40b3834702fa218409785450dd614fc0c084cd02a618dc25280d50951121635f883116421ee403c872d0c720a4206ac72f0e9e1212064c0a3012223b41ae863b01aa03223dcc6e90a8a0a4420b47b79162145a035c37900d51ece11d82508f630b1c44186cc80d7110c03540d38612034c26645059dca096a0c3c0bf030d0e7e1b7841d0a6614142d6836f083a110c299806b0aba0e7c2c44415818210523d7c6b11d09115610584548f5b18dc476459184da16423d5cb570f51161e2a285868f532b643ce406b8b5a01aa3d3c3c705e11ce6048859883af15140eb8178873309bc13187a683af18e441881d6871b02ec39c4253871a0e641ed4235846a094a3d3c75f1062204233dc26b09810a7633d822e830f098c0c3829c8f4b06cc10e47a39d0a1e4674d86fe8ad315a477287911eb51d665a88d9b07921d623cfc367020a0f6a272c2e509c9052e2eb8b25029627545ab86d7140a280c33481f28f3b27e436b4339889216b405182ed06720f523b9c9e90dd91ce604f811c89cb139433446c381461a4224bc21f023d106e344861a863f275418f8bd308350c8e1918d748913004c00a86c284a3122412841b183620942245c489091508fe0d8848a834b069411f4235834a08d217fc2ff092d1c6e17f8ec28dff0bfc760421384261ce20e7c1cf0e7108ee6f5823a8def360437b444796162d5a0c8c0bf0321097e12f84468c97142437f442188422d522f4c5e916a9171e103871a8b5f192c5a64471803e16ba11ec0f501ee08f20b4c47102d1033e2e380ce8d2727f434943198ee627f435e83188e8700ec09281e3009e01ca06cc11501b21d0a30dc9d50c35188e2f586228323098c0c840c981920bb238cc7191ea91e6e137826310111da63b48f528f33297c7aa4615961220c430a479790621d7c40344619b9e)) (q (ReplayFast.packedGroup 6 0x9416185d90eda005c2bf856f0aee16042e285d1178a2c945498b4d007a084429c852d057e2294003868b01861a24014829101ee060c37381950e9a1e540bb8159095600dc331807b00ea02dc082879f04ea190c226807d0c76239a003c025114a0afc29680170b0217645a68087042214e43b68b2507e207f4003826f001e00dc32a8123008900a634586890131001e014857f0ade15dc2c085d7164a08441ea817707b6001c2268089138e037c4ed83b2817b09d42604099852205e41598456812f022407e40879062175c2ec837313d224c4012876d164a2294198808701ee1b9c22d865116ad021e161809116ad01860438b550bae01844988b4d0eda005c2bf856f0b0217142e88bc5164a112410885390106003c00383d5024602243a387cb0766276c2128b5715fa0db4118852d0dca150410c8307012e030c4e2409192621382043c5d700c224c43b68b2515ba2d5c57e8acf140a280c3348087037a25b41f640878eda24c456e8afd159e280c50286690c3101865ab85d70bb201844928add164a0094161808701221a2c34480d481232b7449287970dce1e64262408796ae01842bf8577004a0e7401e850880c32d3400b857f0aee16045aa84490422018400380838602169a038c52d0e0900d656d84cb159d00a604c809f046d00962ec876d002e15fc2b785770b02175c5e28b25169a00d445885010a2600945aa892515ba10fc4ea87730dda185c3b589ed01861a2403880c316aa009c01484e516ad01c608380bd0106100c04f80870a8a024434884d7039a032c07481c280532d342c584a500e204f401e8b56804b00d428985011162175c2ec8b4d002e15fc2b785c50ba22f14592814b004a00a401380c9006a009c01480250a2617645a6876d0afe15bc2e285d1164a249449c893b0d4a10cc2a283e7055a1cc413a826f0a7e0442064c0c90c2e051420b8b56828b1a243b687710a8a05142728b5681932d34219876d07ca0f9c1f183c304e60324079827503ea055c0e540c9822220dc26181f9019213c45ab41f9853e07e403980b50b1613c45ab414b8afe15bc0a5892507aa10ca19bc08501f909ce5a6807d04ea0ab4344844e80fb1db4260811104de20dc03e414b8afe15bc2bb858104e60f54108843302ee2754003876b00c100d61ca803516aa052a0a2c52d16ae12940ac827a820f2d542eb8b25017a05dc0c18770810f2d545a68083013e100c1ed80910232101421089930abe162c29684a502b201c4043844104ea05ec137881b102a1fa408e833716c618ec5468144817b2d5420b8b56806b0e545a680170afe15bc2bb8581178a041c07b80f5077600d420b8b56806b065c5a680bd006a10cc1e084f116ad0eee139821107aa05dc219800708a60182083cb250bae22942ec8395169a1db400b857f0ade15dc2c082110a720eec21989d50ee6185c3b8876b0186060c37383db02ee00dc2ff81cd020e1302139c57f0ade175c33c89e9085a0ebc02f827287ab160410883e9046d0f0e5a680bd006e2d842f5867a8783162c29684a500e20a7a1ddc0170b0217645a682110a721db42e285d1164a0fa41f380070b9e05dc01b8035053e0ab434483f1089e09bc293873a855b2d343b6854505590e562ec8b4d0eda005c2bf856f0b0217142e88b25124a24e449d8b55086615141f483e7000e08442e7853902ee00dc01a829f055b20c4261880f04de130430785270bd5084604f848883f707ec108840c84e7021411bc00702ed005e00b8b5680fb1c3440786890a89005e5928bc50bae15dc2b7857f16a208dc00b807d1162023435f803d04e611344f483d484e72a4c00083310a8a0e5414882ee80fb2c945e285d70bb217442e285770ade15fc03e8b51046e005c3b68001055a0b1c139893b1526182435d88310cad0e5634583cf0226271c45d88ea85df1db400087610e9e161a174c9e5138d09ce5a682ad07860edc1e083bb075e09cc163876d16aa2294174868b08e10ba60f983ed072a27644f6866d15b627e45678aed07e22a4c40a82ef05d60b24174865f14ea1c42336c76d0696162c2968071053e07e401d875901c619b2388c71108691d66398863f106e13621e1c9db03e61a2c2384273878610cc5a64017802e004400a82728ca72b6c32946518eda05e414886510f1e1d32238c76d000219a43448a050eb108de03e82b716a908c62388231046e2d823b0c76d02f2132c35085868ca724c432946c5902a20ac406467f90660a6a336c8310d8a15240e1444f8eda0fc40fe826f0c1d01f62bf876100fa1e8c2bb85d90bae2c9400089d5124a19b43d3844f05860e745a887030d1219a434588a50ed60f5405280a30dce20c433f878508b51e9e49289d503e51e8e2eb86788f33198430c47618bae2494000856f164a2d443b88b5701de03743b68001140a1d66172874d0e9f05641a5474d8d76161a16fcf411e6e3d1c25d8f5d05bd1c9e215853a8d7314b4393466b8ec21ae21d8cb550cd60ec22dbcda51b7e16da030c01f0032026414f83da80bb018402e83b08e8f0fa404c812301710bc611584771ad61e046d3824505e22d42306cf5b07030e043064415883a1052202c119010a101211dc41b04751cbe09187468e331c647a9472d857e135a319cce3025618ca38bc7cf09911b7673281d88c1b11d430683bf164a) (ReplayFast.packedGroup 6 0x2d541b383c115fe17640618801100a1a243458b4d030e098c5a885750b0a1c3c15181e9079e19040bc808710fa08f41b543cf84c61ff440086d30b1e056429685a885472d3400082a30d2619a21e1c3c115fe1a7c5a843c1940a280c334436582ee0f4437241df8d7a1b4c3c587bc80bb2d4429687fd0d121a2c14881df169a061c3fb8801100a0a9c16b8b4d04c62d540c986f905662bfc56586cf00c21aec02e42a396aa0d9415b834b054610ca1b5c3c108650d2e15b834a80bb2d5415082a902b21e2c26f85a90bb61ef410281ab056e01720efc52d0ffa1a24345824d0492090c0618801100a2d3414882d7124a2d543878b5116aa0acc0c9836b03be1aec1ba436b853e0acc0c18b5506d603441e18061086609d415b802487870c840a543bb916a23c21bac2a105521b221aec3210ade2b2a198c2810e810c7e57e86a717de2b0a168c45105a10c261888ee4860f11b42b1430586c6180a089c68b060a0f3c59089310d161874457888313d222ec0898a9311e50c1607680db0a890bae3b68b5085b31b8c29240e58522229419840e181c203941d74231850e08c204bcb4d04ea025c0bd42c7856613e2156c59d0a0d0a2e0ab81df0cc509c631d8281022909b600383448427084c6ba81cf03a235445cc8d7682930c2c0a4424f81ba191a09ac9250d49037e31880de8217042c09a417182e21c5a112cb210c2d08664fd86d883ef10ac2c841c986ea0862083c6e7020d06ae0448746834709b4393419b906e1b020aec3050c01053e592824e829b007400c81fe827f008c00f81fe81b3111c2d6872881ab16cc2d181e4814321f45ab40438822103c021830b0612081405083f504c62d32050c043032501ae08283ef063e2d52021cb5702ba2c84181830b0612101c200840b08222a4c06a8a03140a05341f8826f00d624c4492893b135a0acc5aa8545079e1bbc5a68043058e09c4296872116a2063c227873080d7057459080d5140605341f8826f13f22814236830b0612101c200840b082222c45a881fd169a14b405080d502ba2c8445884110816103c2038303140605345a881fd0a5a2d34609846d1526275430d831515ba16b42ae806b09b610841ae88370526152c2a2814f0a3902865aa85c902b6153409f816f031e14e437582710302028406c81aa827f2d340a98157027e09c20b7c4ab060e071a0a7c66101620b0c38140d581aa053c3b68b50829f24e420b8b5511621b6443e823d16420c2c20584eb0a5a2d341ea82ad0e0a133206ac3031526057459084070816104445880d5127626b42a2814d044a20d441680a301b20af414b87b111ee23e422385ad1596088c5a840d581aa2d320a6c76d16a104f647c82c905d60dc40b78ace81ab0574590819b03ee0b641f883bb030213341ec8be90dd60a6c5a8840b164213e41e1826f102a206c590830311620f6c0518b2109f20c0c2038401081e102c20888b113d2279406a81c90346197c31d82ed022a04f4093828b02be053c0a6855d054e2d5429d810487b7273c16e89d311f207221ecc3bb01de07dc418867287870b1c44186cc87772c840fb82d909f205741f8819b06062a4c203840f08161044458854502f2201c0c1882d099a028c1e180d9057a197c5a889e510360bac1dd41f786062a4c0ae8b21081622c4374863916a21db4149870d0daa206c27c88350f621bbc32f89e50393088c3aa419b9642102c0cd82c711061b3427c876d16a1066e27f851106062a4c0ae8b21080e1004205841103361ba41e786290dde010c4f481c90eca2d420e4c0a309f21e6c39c419b8616066c0c083d08337057459082d907e20c0c5498407082222c42a28179100e1aec41680a301b22d4415e865f10362794175842e82bb2c84181830b080e102c208868b0d1226e44d98b4d01462d5c1488a9307860af431d8115106e0a240ae851109fe0f542a2866905b2203c35d874d09f21cd40ac86f50cc62d440fb865102790576208840713660c0c5ab8a9308162c8434589b90d120a441e182bd0c760bb432780a3022a20dc5a68309080222c40ae8417047a147c5aa8b510eda03dc27583af055a03cc2c580e90a720724303415d8822101c05189b306062d5c549840b16421a2c4dc868905220f0c15e863b022a0a2441b88b105ba23e447b840f0a8a19a416c81830d7613e440784cd0e6a05745a883bb03360baa1eac417047a2d541e8866509d60ab21e1c87d094e1ec21ddc0b315862d5410584d281b318ec31c82d901b100b6051802c87670c841d7439d8a6212121c3cf411e6e12ec7a38f5d070d0e5615f858a86e71db456d8aca860f18ac2f94301840a0fd2057c49102ae1234219805f015d0bc609184bc855b2d5420e8085075d0a4e4058bed100d09ce1f483b281a3021406842378a6a1dea118c52b08ce138a10cc08508a908461888ee883f3113422189c6839b1e041e9862c83970b1c44183d882971d9457f8292828b04a421d811a820f1df413d40f78eda130a06fc2f1045d035622689e907b503263218438817b0a5c5ab409993aa07ca043c76d0c8901f616086de80f709d4012406380c62d42030c92516aa0afc35240258b9e05dc0298110800f2d440034017969a183c05e40078bae2c940038b55124a005c4ea81f2802f001c5aa8add16ae1a2c492868901a9001e5ab808700c2)))) (q (q (q (ReplayFast.packedGroup 6 0xba03ec27d051a041201ac27d004900a60dc873080072d4457f83f680032d4400186890d160a441dd8b550eee1afc1c4803515fe0d24000802902ed00d63348545059d000e1dd8b55002600540688aff07762d540e48035013e12242c286890d160a445908b510eee14b441886bf06da1f2c0d580650cd2190419786050946000c100831a80cb1b9c1508783101d00d6345868916422d443bb8653006a2b6c32086bd0d261a843f587f50d8e05040fd87b480b7001c5aa81f7114a062c1b383111d6a3d8c19d851d1cf207642a9854307560c2412d83610516016c30f865d1de20ae476485ba809f0eec5aa8367000e01f401c8b51021a01f401c83bb16aa1a243458291164210a41b380070eee2bfc061858f0cd2190400086d7006a0c8421882950a9a06ec042839b08ce14ac0bb868d00ca0f7c13a8589009e0ef41e2811c821b14d4020818b03ee1d24086809f091202142c2857507620f9c1f182a3041d043629a800715fe0d24014828709c500a6344868b05222c843bb81830c8200a436b803505860c84038407d88ce1afc41883bb16aa1a2434582910eee2bfc03e8a930d7e1a2434582910a8a21f4217407d8a8e18ec03e813d152620c43bb81370b6a04bc086817c80fb00f41dd8b550d161a24214836715fe030c5a883f707120f4c2a6807d043e047a201ca930eee1afc418813d0dce17021ddc68916a21a2c1dd41d79526075a1b2c53906c90fde344868b05222c841728641010d0bbe20e82ee861b013c18643ef86f20e7a1f4c2c9066a23c21f0c007164a15ca1efcb5506ce1a6a1edc80f17ae20421ecc52d03160f3219bc52f0a56233a184ceb516aa11cc18440c7969a031c19b43d3800e136a10cc8a512720862179c6eb079904de54982b50c422bfc35f812f026e16d41798a4e869f0a3c14b8a930c6e14820b8c171069e0b221e7c3d10ac10eee49284e6854f0a9c609831487130c842c98291029505e60ca862902f10dd62ef861086a308d42f181548237110c08d417f856205fa058cb5506a202c21b8c2b305ad0d461618346867f358c1e982f4863b16dc3c442bd9b3616da0e1c63b067e0af2017c2a102b20b143a9831c805700ac01781c2868b17e422f432b817e2d320f5cce3169a04ac0f541e993f2021a068c36702ee07a4068431f891e124c1aa8e84843b08ac10e43138f9606aa0b1c16311cd05c647c88f702e20cac26440238046007434d8b5485ff023c05383de85eb35ac3c0410596aa041421942ef808614ca171c8310aad0b3e0c18459054205dc0ac834a827717842ef880681f7069c164405b820a0a7c135813b0df9011607d805b00890b1e6de8dd2855339e41d583f6854b1c1c5aa427b9aea35dc3a5875116c509e625083670e5509ce2aa82f50951067621b819c84cf05f42b3866f0f8109965a8876d06a10976223856c847b14f410a4229940621f411e420d8b260d9c2d68588840b0a4418f4203817e2d320a8c1510af108062c9875304020b140ab817a84030afc1f041df8b26181a0dfcb55011209ca0ccc283033e02fc133825c83231aac5ab417f9e9612c4306416d924a1aba01dcb4d0032007401d80450df90586010809682bf20c4340413d8f7a04dc3da410f93f21a8a064c66f12f625ca059c0f101d20eb2057c267084502465aa841d05c501b6140874480c71594147402796ae009c3fe80630bb21a24345815e80c72d34013880500c6107426782ce80c704f408784670b2614b41e780c30326018c10686e502a61c1416282bf00da025a031c0c3169a098c087813d004e032429683cf0ffa1fc440088050326018c16182b716a202bc0bf803702da1a2404840af84ca05dc0f4819904ba0d1405282290c29018e23385930a5a2bf4252858b16a205640838161006e099405780b3127e018a0b0c0c300b61d4c1b888810cd1057e14886aa827b009c3fe88050ca62d42087c0c9004e1ff435540c9940628143344027837e2d5c1e787fd01861fdc400880503261a243458b4d040214b4152829103be0204013824d01921a2c5ab8689054a0a443fe8b4d0402009c5a88299100a20043fb805d0a5a098c1e780c302ba00dc2608a930536048c0b686690c82043c014887d158a056c35f82c302c22b5c3a9813d0a1a162a064c17707a20d940c1815f0cd21904163829f02b61c141618389065e0322013cb4d100a20043fb87fd0d121a2c15281df01022d5c148852d037e06441028b51006e05b45ab82a50fee2d3440288010ffa0174344868b03be02040df81910406020c14d8a9305222d4414c8205050214b406186690c82043c014887d158a2b5c09e84cd004e1d1422683bb09d905b635d827b05520bfa09ecb57152600dc14881930bfe18ec2cd85a104f205b409e82e10e9619620efcb5705220b5c2fe8aff0566077c5a842a58a5a2d34345868916ae01743fe87f71002064c2ec85c708ce0a440a383a30a3908065ab8b5105ca1ff4402868b0d122bfc3208034837f01745ab8a9316a20adc29680010ffa030c3fb880103261a243458669169a1aec1528263037e18ec148803d028e0dd41778271062608042cb8595089617aa1c4c2bf0712025a1eac36715890f3e0618b4d04c6193c37e43c3883a025a02ec05d16ad0f06027811086d70c2c0c4400988960022151c5430aa62d8202ec3c300ba) (ReplayFast.packedGroup 6 0x3af42638166863339e43d7831886fb0de41be8572879f072c2f343cb852e23b4226878c85a3030416843c789420f521bbc4d9106e0ae20dace6f1d0218f2071c3ab036903861d680e101c6153a18cc3ab0f2108c657f82da814f029c118419b86320dda090c3af033604821e2cb570e3e1a4c31c837687832d5475a83110e4908be344822e877b0c0c20a43bb96420acc4e2431783160c5a1dbc8a504490ed6193828c84a735ac12943b182d213341a043af9612156a1cdc3a30aaa23c21bdc44d0b790dde1598adb0f390dd61e4839886e71dfc107405f8582164c02f40a796aa10a404280a686bf39b408a42658ece0c9a0fbcb5502a6099401f829e822b07dc08a420d8bae119c106834086ab18942b9420d97661574106434985f6106426a434188ce17d2198c4af0f220cc219fc69704a90c36143872285b727e41b942958eba3d8c1bb426596aa0b042c983b6814f2d541608593075d023e21e826502320a5200ec08f014e0b6a00dc01d003609d4060830c80f327e403c433b924a2b3a198ced50a360e02195c0cb16a105fe76a849b1dd2127c34b817e863f110c3a2419185820c920c7c46d0321003e009800f031e0f3a18ec00107410a2e296828a863722c4226840713850c2645889db08022712178c07d1b3a16da16dc3d717720f72136c36704d9077e5aa852d0516077a168c44307950a9643e8a0315262bfc16d424986d21c2210fc1f507f908462d9800881af14b4315404b8096035c08e41ef83520cfc6a841c19ac6087a08ac791042202ce1aa8e8080ab2d5c08a85e30bb201545aa89250ae62d4202ac115049a0924195805501660b445a640b396ae0a9408a85d9172e090c12680a304920cac0f7805116a20a9c2358151053e1a1c2f180b316a201a45ab40b38a5a054c0e08b4d01460cc405980f101d20afc1da815a8167028c19882bf01650a963b68b5080ab01540f74115822a11b42b1411596a204545aa892515ba1b5c5ab4115865611240518281022a01545a6819301020f3a0e9cb21114a185c0e982a485df081c1e941bb82b21aa42c981ba859f1b9c37d42c7899a17da15cc125078106a60d487810dee1b2c10e428d851a2d42150c76308c10a361e4870a850b1d7c326427d80021c3212ac683046d094e3c081e6846f0bdc1a0407796aa0d8c303406f846e01bc03b407995b2249403c424f9b3600d20f6c05703d907560ea8566848b27a449989728477175c0b2422f93d224cc4e1422b889a110c1f6405980021ddc403404980b20122063c0c70f021bdc36587a4843f03446b586f7067e35443d2410d88f6043208fc1c3039a11f403e811e84271dbc16740c581a20312108ce9d0dfd083e74e871a84033a6c38d41fb8d620c7a0fbc6b11d0d07ae317831e83b3084c6d5400b8426002a0e7c1cf1b5107360e78daa8387073c00541b388f20f1a0d8c4791b4d06a61158254834b08ac23b40c78366095200ac015018d068636d882d102e204a0c2c30306e905961b182ee82871adc5ab410b85e22d32004c28500110426084810a816b0e8c0e140539bb608ac23b81cf19c6013c09581cd00a606c43af8789016a11e43268d508283338c0958244826f175c0b2412f93f2052a082c1050eda04bc3268b20825f04146ed8d5103a2073c0058d9b1b5211f40d887890b6e08ac316410d88fa0432082c105025e1d9440c8b2100ba0b8a097cd630426041467181b308ee0cfc0298dab057a09440f5823a824711341a7411f8f1206c2086c31d03610416671812b1aa207440e781b30c5a014c6698479083602d43d940d1836611da05acdab1b4e0ee203ecdb107920b1a03dc1230112040a039c75f01de1b8434e824e80d32c8402dc8190ebe0b8c0ca864116421ddc57f86690002280c5614053801636ac23e404f99c604ac06240038bf6000a01ac37b04a500ce73c8e810c7900be3758560805302a4255402382a60614382872d0cc500360068b5480230a2c13a400180022d32006c3e50ccd000e15185ed0a3900065a88001005e0004008800f001a1a24345829116a20eec5aa8367000e030c0d080530006119c1c4804f0b1e19a432080290a52148c114802308660f9c1f1803309fa01f4012806904e900ce02981a10022003c00680330a2a02cc01a82a280532d541b3846716aa08a425284330d1a00a2027c68b16a21a241dd8b5500020684001838908ce014c008800f001a0d9c00380370a5a068c3a4828b00e60eec00081a100062d5401384670a5a0a2c3458b510d120e24008800f001a0a4459087770d7a01ec1dd8b551d6a08ac669812b08ee338c06281cd1aa211e420d80271bb608bc0278e65000206846cd81cf1b5216dc11d862f1cda0d7c37f815d075639e4740877f1d7a3b5c108847b08fa122c24a82f90622126c296828b006e1a2c5a886890712119c008800f001a369459083c90eee030c556806104ea005c012826f106e0a244078db10352050c0d2805a80f71b5c37382a102b21e3c252880f057e20dc03d40738cd21904114858b07be193c0f1802500e60a3405a8104805f00bc54986bf0d121a2c1488aff01a221f421740d18d7e20c401e86890d160a441dd8b5515fe030c334854508060d0c24b83d2805f2a4c345868907762d5457f83f708ce1afc14887770c9e048c296802f10fa10ba017c6690a8a)) (q (ReplayFast.packedGroup 6 0x5b40008007001e119c1db852d0086138a019cb21001e2d345ab818b0516015c00d804d0461006e5a6818b05162d5c0198ddb19c603446a880c7039a2d3400d8d9b0b6e1e2408281e7001e3694590876d035e0ed401c852d03160a2c798842705123d045ab8ec9062210a416080571d6a01347c680731de20f0c03f85c91ea61da401f82b903c61234070407f9ec605fa019c05716a9006e5a6818b05162d5c03f8b4d001e366c1888ddb19c603440e18d51018e073423e8e65047e109c73c83ab092a3cc40f38ec9035e1d9c1dc87890cea097c24c83b51cda0aa4059824b001e22940c58b571d9200cc2f2825b169a003c5ab818b114a00cc0268f8d011e2d340078b5703162294019804d1f1a2c847a0876d00363d8c7788254811f059477886831ec608e203fc05716a901ce00d816480af003c5a688a516421db4153892513aa036400083ef1389006e296818b0516028c144841d06c61024209801b0b96024403b839f0d86051408c80e906420354119404d82d20724073403396421db4153892513aa000410689c48047399473c83ab0715003e04f8b5715fe1db45a6800f1642008c080881900e60acc29581110002119c2a4818b0d320a94184839d006619840de87a10d6500ce5aa81bb058213ec1b3808f075a1e84110402396ae003c5a6809f009a008c02b8f6316aa0c447648ddb19c603446a880c7039a01f43c48eb503ce2c840d78767053a0c6476a8ee9094204140fd82f9093214d40c583c91b620a2c6cd876308c639bc01985e504b60d8403f8f8d046208e4798868301a63bc203fcb55085207dc0534057813e09cc0074023969a2d542148535164200e457f876d03d20b0427d83ad010a02241e88023061901365a6800f16421db45ab8aff15ba2494394831d026e0eda007cb21050a376c1e48db119c603440e1847f1cca08fc04f8b5715fe3d043b68ec91aa2079c06381cd00fa1e240f5804d16aa3ad418882f9093206bc3b3829d06be3b54774800f06c60d9c25082791de23cc434b824b05620452007c04d16aa0c447648eb51bb6338c0688d51018e073403e87891cca079c3b68b4d013e06bc3b3829d06be3b547748e6d079236c40e1847f047e07ac17c8499031614b47a08b57001e01345aa83111d923ad46ed8ce301a2354406381cd00fa1e2473281e70eda2d3404f81af0ece0a741af8ed51dd239b41e48db1038611fc11f81eb05f212640c58b571e82000403f8ef10d2e0d847b1822d0552179434182f71e9612d416f825908de1b742318d9b0ec5003e7c682311e62092c12b80d31de21a5c1588f630ad608e47a98f550d0613cc2f280110552003c041805708920e3208acf8d0eda18d41d08f63140a280c56b8ad30ad62294334841f07a6270a069cf8d169a027c5aa83111d6a3d045ab876d077a0adc1548f6302cd01fe5aa8593001a062c1458443018210743ba837703bd01360c5852d013e2d5c57f876d15ba01e419d846d140a280c199851d0a860ce4161876d15ba0cec236852d03162d34394892513aa19a43b8822b06120de406780c10e5e04541b5807f03160a2c29683a707520afc01180d3009a0b4208ac347023203f4093812900220ab417f409f964a0a1404f411180e6206457f876d0e5204045aa82b308520b0431a83a109f60b5c1d6846d042a1a2408c822102b2083c2a4409f9bb6338c0688d51018e073403e8789023e2d5c5928007046204446cd8da5053a07ec0f38f3115fe0f246d8876d1d921ca40d78b551d6a1d8c18882f908c6126473781151daa3ba41258237025a11a404f412d8eda2d5c57f8b25000e1ca41e4818b000e3e345928ddb1d9212fc1ec8ef107a904467328ddb03ce338c6a880c7164a1db40d78767053a39b45ab8aff000e1ca45aa83111d923ad406881cd00fa1e241af8ed51dd2047c0f582f9093208c4798824b169a3e3412b809f046e062c7a0811104de0b9c1ec8ef10d2e0ac47a584b51ec60e047ad88310c420c4c3b441118eda2d5c5928007022220dc1ed880d025a1a2416b89390a8904467648ddb169a1db459280071f1a2d5c1188aff0e5235440d78e6503ce338c0638767053a39b45aa83111d6a03440e6807d0f120d7c76a8ee9023e07ac17c84991e62092c12b852d03160cfc06186890d160b5c1488389056626d44d5814b053201840c186bd15ae00442d881110c7619fc0b88296867f1db459283f0813f1db45ab8aff164a001c3948b4d03160a2c2968f8d1e823b24236846b0a1a0d7431a8f630b9e062403083d10022027c33e82d105523bc42f2833e84af2d541888eb503ce3cc47a08b57079236c435682a91b3617943b1825b08c60ac436e8f4b08de12d412b8487070e0adc7788258846f2d5c592800704623cc47c68f410eda2d34764855505523d8c2f2825b056208dc7a58683096a3bc41c08f5b056f110c060872f1ea63d543b4803109e613d415c87c705a220dc1ad40e785122d541b3818b0a5a0a2c2c9800d0022009415b83df05ce078c15c80e701c10f565aa83111d6a3d045ab84631cde045476a8ee90d2e00cc2f286831ec608da1e1c4a10492056c2358070841f1e8421e41f993b607e2100c26316aa0d9c2c9800d0bb502ce76484c71daa0804059820e8043008400f8019169a03041e1417f83f60c6417c817e87a71b1419a41679d92) (ReplayFast.packedGroup 6 0xfcc76881ff028d023e1888ec906e603c434b83610eae023a08fce790f5e047a096cb21021d043624f812c81330264768857b093e1a14282810c825b12bc07880910d2e05141a8408f9da21a1409a8b2502590056094808f0029043609a8f40809f3ad47648b55062206940e7804f0b6e04342d7849f0f12338c10e812f063203c434b84f7025a12cc34280911da205540678089018e00d409c812881bb0c6406e415190720a6a0a4c9e50eca0cd42c1882f0c4104b63c984b3012204b40aa41358f2612cc0488235025b0224094812d026a16fa0a2c1450111051e3ab837f0eb5051627b8128828324ec0eb41358d1e3cc2099c04f03b1034606881d8825f0994146411f8756047a067ce79019d0376078869681a70374069404f834a013c02e40d183820344129412d9eba142a047cf5b011d04a67ad850a824f3cdc7a340919ec60242090cf63071d026617c8098823f097c24c406180c20ee208cc7670771045656e83b2803f11b428b40198032007a088c14119c604ac03040a784a2029a086c10d014d0136026805c820b18ec1bd40f19d920c442bd40ef9d920f02074cac318222b22063cce3029a031a073c0611b71039656d812e81c726f44d8834e81c32a4c7aa84b9144e0422054c537094a12ac05484e902f50366003822c81ab1ddc418814681a703bc3bc82d6819f06d475e40c995261afc16640c7826600d2062c3630bbe0d2205dce7901c502e615f816e81672c0454988830d7e0a44527408b8c6e02ea02ec1a503dd015e3e5808a802b02241a8400999c604ac03140038006005448d8b5700ba000c00a8057001219e202ecb210ae5015e233800316ae220c4f4801512361d7c58480c90316229433c80c10bae0c5c54983d9068223c405a840700ae0a3a00ac00300ba1db400a405d96aa0174452818b051614b45ab8003110627a459089310eda044c0ad842d016602e41d2839b11fa1d0c03b401f803e0582059c93116421a2405940b9845e270c059c00104090276295839680bb000c4f48931164222945aa809d01960d8c4e1805c813b000c3b68b01013a1bcc4f4893116422d545ab88830226081407286890cee19c4122811907d6187a04ec09d00022d5a04ec8190eda2c84171404f83ce0bd2026c1e7009900262eb84670182062c1d880cf07b2002404e83850416013c2a9859f0bd502be2598f40814f39e41d58494813f0ac425840999daa127204aced51dd5002e005847e8127070c23e40919f1a12da047cf8d08e902267c683be80ff270c0b589c480f316ac1e540738a120f3a02fc05f16a90056233818e8027004c00a40398b9a00e2034c537043d018e0d98061835206c202bcb090241013e2218690809b03143c0403f85f2126a019c53d0321009658483af00c500463348484801f2c9400382da8007003c5aa876d16ae000c23382a6801f2d5c0348b4d001e00cc0408b2100ba000c05f827f04c6067c5df846908d60f440128189070616a4008831b09020182019c00f169a098c5ab876d00660a9c590800308da067c0a58aff06421b440068bbf05160b9c2e1829f0c0e0224219848301fe16a407883d1012a02e43e5836c80672d3400780030b0a001c0c3400396ae2c84001803300f22d52019cb5700062d3445283c5001e098c56d89f9029600043af8b21078e2bfc36785e9001a080c0cf804d0e1e05ec14582d90335002629185430a39000e007805d16ae003c02788a50eda00cc590800916aa00fc13f80a304062d340a2819f054e081c1fa819904c2003c0198207033e185c1be8002809f2c840048b55124a003c2ef809880132d5c5a68057006622940348008807f154c10840398a52165c21580ae8013003c177876d054e3ad40cf8d9b19c60344669804f0a3236940e782bd038611f40b28ef11f1a0c4413f80a30406051409582b91642015473c8f311d923544145852d04c6068c0d98375009a09442ed83ab007e018424a8f410b2a0be424c849f007203540f081e50546002201ccec90ef6399433a8f630071015e03989391276015c0bc8b5680e700cc007876d169a080c2ea85cd16ae09340408b21033e056c296822b07061b0c03982750d1a05442d24073857e0774256405799c603440e18b4d0066003c13f82030572028c0a285d50b9a2d5c669804f0a32073423e82ef0eda0a9c75a85df1de2090c7c6831102562c8402a8e791e62067c7648d510516079c29681af0362366c45283ab064e0ee402683750bb6094415f84951e820be424c849f007e04d42ca81e50ef6399433a8f63007100fe15f815b045600341c183c28067003c02e8b21006620643b682e280733cc41d58769066100ce5ab800f033e080c1418b4d00ae35440e88ce3018e073415e812b007e229413182e705162c847788db10792070c23f805d03ce00e45aa83111d6a3cc47648f4119a606bc02681b104021da46dc8f8d07323d8c1288d9b0065015e01e81ec809b1cbc0fc810a807f00e40078b4d16aa067c145826305ce0244042841d00ee165414f83630b92170c2ef81a30a5a0f642a982c70d72054c07481c7012606740f240398eda00e41538b56807300e45a6800f000e061a01cc00f114a2c8412082470072052430b800116ad00e600385f7001d00ce3b1846102fd006e1b180430c05003e1958b57003600cc590876d16aa))) (q (q (ReplayFast.packedGroup 6 0x2d5c1628a03140a01d433986eb0cc5007e265893b01d1000e0018b4c803b163419b8662801b0c4476481a5009a0734049823f092a16bc6a880610f1219d404785dd16a2037c0018d6280172bfc5ab40079aa200ea000c8a5000a0034065852d08ce00045aa89d510621d7c590892515ba2d5c310805904fa011c3c280b105e50006590800516ae00042338831000e00bc02c4001800a376c00680031ac6016c0ec807d0f120f245ab812b19a636c4043870b003a0c4400580a71d92047c00f8f311e82000400f800501962d5c1b385d7083a008429985930a5a119c418805904fa0a94375826f0a8a060402484cc80033bc424f8ef1001a0f240028ddb000604ac6698db1010e1c2c67188a5075639e46b180cb0ebe016c0ec807d0f1200747648d5110621884023827d000219fc3e18eb5103600ac38c8d9b063212bc09a8697004d007e0018b5705ca010200ec01d003e1bac06c401f800a2d5c418801e803b0034418875f114a27a45ab802511060b72006c76d00ae1bac452800d16ae001c0238043068100362d68b5504da015c36d83670b262c845ab8209001a08ec29688a50dce1ba437580a31062001c00082b306820ffc26c822b03a6023426e85cf006e007202dcce30381015e5908b57106200140008292809301c40a980b8808f0004112402b914a274c1744027800a376c001834508c63bc42c983671ac600040fe86171aa23ad400680cf02721e4c0948121002e0a547ab812701de1b7405d842900be07fa00fcb2100b100762cc80490a71005e11a8b2502a90056355822f0225001600a8005030a2d545ab85df0eca2bfc183892515ba1c545634015800a110c2ef81930a5a071400a8b570d7e033413188310eca17c41c8814700da0c045aa805b0685005600a80050bbe064c29681c516ae1afc066826310621d9457f806f0886007c458830b0602188416a813d06ae02941a7802708ce26841e6802b124a059419c82c3003a1c4c307801704ee1c0a015c005004e000c3b280cd0bbe098c0c9852d038a007c185830116ae22c457f88310d7e0b54052844316aa018c02b80470055009e00280cd0bbe2d5c35f8765003e064c13188310a5a0714185830115fe04f401380e30e51016e40186e70dd20d52013c003000a064c2ef80cd04c620c45ab801500de110c00f88b1061614b40e283011e820eac73c8e651ac60f246d8800b0eca2bfc35f813d19c603440e082bd091612547648b551d6a0c44031805701c216bc0238f31064635443d280270732016a00fc00508862d5c57f87650a5a064c2ef80cd06820c1400f8b55124a1a52037cb5715fe1d9400285df032614b40e28a930d7e03341318831110607c428b87b70616042418082670c420b5409e82ab004a1c743e1857101660a444f389ef12ca296c1118329088a2c5a031c00316ae0b94020401596ae064c00281370029016e1d58e651cf23ad401180951da21d5c2ee84611b361d8a023c0c90c6e2a4c35f876515fe05440d384a3027a18842f888770f861f2403f8062804f366c13240158bbe0bec26880c5055e052a002cb570eda2c8400a800300b614d40c98027031a0014492816107c20a940ed818103ad010657f8b2103d20a940a04005802a000c5ab8b2100b601045aa8429017e098c03d853501fe056435f8a9310620d34045819300de2bfc3b6818d058201cc19280470156025c1348005015a159c220857d013a11b4368402796ae00540ca8027020d01fe53c83e880e70bf4214807b050e0214081812504920aea031c7c90f86032431b817d03aa21dc47889e502920b8439e405582321e2201dc70b0256018a01cc2dd020a23b2013c1590de100563b6801516aa249456e89d5164207cc18e8b56802b00544988b21004e27a41f640319b3604ba00acb21006202045ab80e504061db401c88a51526028c14082630a5a064c00a8183032a281435d81070dce056406b85a90cc60f441098249058a165412e80b700ea0a7c31f80730896043200ac00316ae005406d80ed03ad00560018d63164200c45ab80e500aa080c1778f3119c604ac01380e71aa2064c2968263034a04cc04988a507561db40b08eb51cf20c447648e651de20e4c15983bb07420fb403f89d919a600ec0858ad313da09ec03081110ed2122c1ba8495004616bc0788697002a3d02086c63b0e6d039e0518a93114a1db436d81a70ab20684314883505660e84115807f15a609c41708b6301f61ccc53c865f145e10d2072cb5701ca0bbc018408799c607046b1863301ce182c324403196ae39940018d63079236c40058b2100b635440e886bf15fe1d94418813d06da1f2c0d5832305ea0764178848b010e039401881611d6a3cc47788ce30f4a19241cc81eb06223d046cd82a10219038635f8f53006203840a1812300af06ac02b8612810f2bfc00186bf0eca2c8441885f10c420b5409e87cb014a06ac013805b010e17640c9822c810f0a944528225069e113401589f9010e0b3c0a0402b86ce064c131852d0b26119c006816f02ae09d40bd802b022d059600186bf106203242ad813d0c6e0d6209ccec906220b2a00ac49f0029025604a81388227044c148410d9d9216bc1af810c82c324942b441478bbe059206ec70b01b904e62828138828b086c1b241398496005627b809f002904d62bd809507f2) (ReplayFast.packedGroup 6 0x16e4187809f002e04a427b8f4080270014590876d0cb50046590876d15b6002c00f8050801300245ab400f80263bc2004cb2500020024006c76d0026229400a400980062c9400280010eda002406180451aa22d340608ef107e2205440d80210056015c75a800d001e0c4476483ab1cf2334c02984950b5e3cc424f8ddb0256358c0998ce300c21e2410e8831029e1b9c15983a115a600c47a0400f964a00143b6865a801b001400080090042229401e8b250eda030c1f8881510362a4c172800f021e111c57682b305920162004cb2500020024250800d08da00ea006c001169a2c9401c80091e821db425083a1064201347988057025600340ab804100220c447648eb5075639e45928b4d19a6014c24a85af00263bc424f83690032000c02e8d63026600146ed815702a6366c12485b7006e1e240208769012e12bc0568017025213dc34b80f100460a1c0194011872a025a006c3111d92015c75a83ab1cf2000c0008b250026334c02984950b5e3bc40268f31093e14b43b683a10642338c6b18133094a08f4114800d0db6065402380108083366c0098ef119a62c9400080051bb6000c6b1814d0e1e013c0dc8d50801300e400c80091e820c44764800500ae3ad41d58e7900060004592801319a6014c24a85af1de2010c798849f0d161a241488ce31ac604cc452803d169a04ac549876d1bb601044ec881b15ae069c56583fb1aa2003422388bf0c96366c1f281ff009d0106002805700060004592801319a63bc40218f310eda1a2c34482910082358c0108ddb00aa05d4025827b0db635446cd804e80ab0c44764800500ae3ad41d58e7900062c940098cd300a612542d78ef100863cc424f876d0d161a241488041169a358c319805d026600846ed8055000a015c0018001164a004c6698ef100863cc43b6868b0d120a440208d630042229401e8b4d1526376c0b989d313ca0fa419e864108ca35446cd804f029a04fc14f860704ba072a02ac27b00aa00c2004c3111d9200145a680571d6a0eac73c800300022c940098cd300a612542d78ce31ac604cc778802102561db46ed83f1008a00ac40d88151aa21c6403087891e820024020827b01be1ebc047824f0eb500c6001805d000a376c13d8719095e005c09484f70d2e03c40188318801300146ed8ce31aa201843c483111d923ad41d58e79164a014c24a85af169a27e4798849f095e005c6cd8129001213dc39f80dc80b318e403c4039800a2d345928013099e016401c8001164a1a24345876d0dce0dc201cc043164a1db4001804b169a1a2c3448291008210a41888ec900ae3ad41d58e790026334c02984950b5e338c6b181331de20084452812b15263cc424f803880b307cc196893b0a8a0072021c2e5043219a201ccf4101aa0034021846501f620dc334887d0071003673283111d9200040028ddb075639e46a880610f12008c2bd8697001a13dc0a680af0b720c3c02c403f9d6a2d54188803e80b304a400b4053800a014c5a640578eda0004153402580021db418a4017802e0094048400d801a2d32008c0050021014600582d2809b0004096404b800a1b52024c0050e19011e0028100808b00140fe4043800a130a020c001053100be0028284805b00140654017805a005a002c005169900b6044802580022d42010c835053500763bb8831100d00060008b4c803704940334013803a004c590801b001615445a8401d969a00045a84013969a01045aa841d0026175c1b7853280272d541b1801b0eee2c840058ac906421ad44188b4d16aa107402084430a6615340df85df002605ec5a880cb0049004e2968b4d0182004c0528125003a09bc387401d88da1ddc4188b2107e20f6c4d989bf0d12047417985450c7601441d181628037006c3b68b5080372d34009813113721284020892512722d542a2841d0a6620c409d401380862c840208b4d0182110c00988310eee002c5648925008d004e021804900262b745a84013969a013429680a30642110c0608b2116aa10740a38b5105d62b5c569802f04de0fc44d9868900360494016804b00260bb441b83d1101e0bcc2a280a10169006e5a68b5505d62c840a3826f07e226e44df89a9136609ac06084430036172c2e98b5106c61074051807702ae008407b81b7035a20dc18f811b0c7603ac07980570c3e189c16183e700d600742a0835300d100865aa8b4d04de107403b8831169a0bac590814707e226e43458021007500be5a68b55028e0c840268b510182110c00d8363083a153429680a3164200bc0cb8037050a0112017cb5506422d3420e80c10e1e01dc0ab834b0b96174c1b185c90a5a110c5908059010a14e41e8802f058a02a407b84ef106e188a02cc321169a2d5420e80c10e1e01dc0ab85cb0ba60d8c2e4852d022a187c31380f901fa0b0c1f385eb03ea02a45ab850f07a2140c331818100d207f40ca832f11fa26a422e4057905a20d416480bc809b2b6c5a84049856a2d5a023c939127626e45aa854502760c12021cb4d00022d42020c77716ae0c0c4588b4d008620c45a8800500022c8431085f10f8e0d3c4d689b307421e1c386403b80161ad2017c52d02ae198c03a82c4804f20c43bb800b16422d445a68001000a196c14280250e022b2c49c893b05661514335878f07b5009632d800b003e00860ab846d0a5a)) (q (ReplayFast.packedGroup 3 0x5c01382270135003e35d876d001620c41b6800500c90026590876d001e0014005865b06da00343c38689009100063bb80150012196c0004017969a05dc12485ee800300041b840158002034a009c001021d0046000803a801f00041d0400d85ae00060008b508013036c07a868902bd001e296807102a600a2001c00316aa002c0124003969a00146718cd3005a0f246ed80031b36001a001c0011642000c0068b568007000400980111e6200140058025001e0eac73c800319a62c8402984951d6a376c5a6812b005a35446b1813319c601843c48319007e127c0048ec901e20c4434b8b570132033c6cd80c7006a) (q (ReplayFast.packedGroup 2 0x2c0124001969a2d440018b550d5a1db40028b2116ae003c009815b001200bc418865b0002004400686eb08da0604344852d09b205740418153000e05bc0d582170289003e5a88005164224ec49c8545003a2d345ab8b51007a000c224893b16aa24c425086ad1642030c345864100360a440c1800f02ba) (ReplayFast.packedGroup 0 0xb510002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x804000800a000088080005000000000000860008000000010200080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x804000800a000088080005000000000000860008000000010200080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x804000800a000088080005000000000000860008000000010200080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 45, 52, 87, 101, 102, 107, 156, 158, 175, 183, 187, 205, 207, 219, 234, 243] 0x804000800a000088080005000000000000860008000000010200080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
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
    exact (j2.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j16.mp hpred)
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 79 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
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
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
