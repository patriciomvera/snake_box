import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x17e2ec598ab)) (.fork (leaf 0xc21642a849) (leaf 0xb956b236))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1722644b889) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1e61cc29833) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xd214424809) (leaf 0x2023e470881)) (.fork (leaf 0x15a2ac4682d) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1aa334628c3)) (.fork (leaf 0x1ca1b432845) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1e638c59873)) (.fork (leaf 0x1822844f899) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x19a2744688b) (leaf 0x10c611266))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xde19c27847)) (.fork (leaf 0x1762d4598a3) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1fa2f45689d)) (.fork (leaf 0xc217c2d84f) (leaf 0x120890))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1de39c5786f)) (.fork (leaf 0x17a2844e88d) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x102a03) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xe214427849) (leaf 0xde13c1780f)) (.fork (leaf 0x15e29c4782f) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1a2334658c5)) (.fork (leaf 0xda1ac2682d) (leaf 0x128820))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1e6394718a3)) (.fork (leaf 0x1a625c49883) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x1722dc5a8b3)) (leaf 0x16e2cc53837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 93 [95, 89, 85] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x11e88c))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1b62744d88b) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x10f1d3)) (.fork (leaf 0xf21dc2b837) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xde14427847) (leaf 0x610a212422843084)) (.fork (leaf 0x1622bc558a7) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1b232463889)) (.fork (leaf 0xde1ac3182b) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x10b13d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x16a2b4528a3) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1c237c6b89f)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x17a2d44e895)) (.fork (leaf 0x17a2d4598a5) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xd619431823) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1f63d4798b3)) (.fork (leaf 0x1be2844f88f) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1be3746d85b)) (.fork (leaf 0x18628c41803) (leaf 0x105e04406))) (.fork (.fork (leaf 0xb615429843) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1e22c4578a9) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1da3344684d)) (.fork (leaf 0x1de1bc3584f) (leaf 0x12a824))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x13e2644b893) (leaf 0x138840))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xb155b2b4)) (leaf 0x1822e45b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(bitC h 40 1 1 (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(bitC h 29 0 5 (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 90 [89, 94, 82] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 0 3 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1f62ec5583b)) (.fork (leaf 0xbe16c2981b) (leaf 0x11d80a))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1f23a4738e5)) (.fork (leaf 0x13e2744d893) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1b635c698c3)) (.fork (leaf 0xf21d432855) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x87)) (.fork (leaf 0x1da2f45688d) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ae324638c3)) (.fork (leaf 0x1ce19c31847) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1c22844e891) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ba3546689d)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x10e615428))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x2023c440871)) (.fork (leaf 0x1762dc59833) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1021842e859) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x2023c4748b1)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1b235c4c859)) (.fork (leaf 0x2022043e879) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1422741081d)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1da3346584d)) (.fork (leaf 0x10c16d) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1722a453889) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1ea3a472865)) (.fork (leaf 0x16a2744c895) (leaf 0x118e2a452))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x1ee39c6b8c7)) (leaf 0x2f85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 45 [47, 41, 13] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(bitC h 53 0 5 (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 29 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xfa1742d84d) (leaf 0x11f88e))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1da394668ad)) (.fork (leaf 0x17627c4d81b) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1b235c63897)) (.fork (leaf 0xfe1dc2b837) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x18620c21803)) (.fork (leaf 0x1622bc4782f) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xe21b435865) (leaf 0x12781e))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x2023846e8a1)) (.fork (leaf 0x1a224446889) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1f636c5d89b)) (leaf 0x16a2944a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x19631461883)) (.fork (leaf 0xe61ac31843) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ee3cc69873)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1b634c4d85b)) (.fork (leaf 0x13623445883) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1622b448831) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1c2344668c9)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12b826))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1762bc558a3) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1398c2))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xb5563234)) (leaf 0x1f22e45a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 1 4 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xf21642a819) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1b22644a889) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xfa1d439835) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x20238460881)) (.fork (leaf 0x1da2f4588ad) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1ca334648c5)) (.fork (leaf 0x1ce1a433863) (leaf 0x12581a))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1822844e899) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1fa3746d89d)) (.fork (leaf 0x19a2b44e88d) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x1b23542c855)) (.fork (leaf 0x1e62d459893) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1822fc5b89f)) (.fork (leaf 0xfe17c2d84f) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x2023c4778d1)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1c23646b8c9)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xe214427811) (leaf 0xea1541a815)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x19a32c6288d)) (.fork (leaf 0xfa1b42682d) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x2023e47b8f5)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x1660d419823) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x16a2644a893) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x1ee3cc5b8b3)) (leaf 0x3d85f0b816e2984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 89] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xc21742d84d) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1b627c4d893) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1aa34c62855)) (.fork (leaf 0xee1cc33837) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1622bc5388f) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1d232462889)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x16224447889) (leaf 0x13583a))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x1ee35c5b897)) (.fork (leaf 0x16a2cc4a835) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x2023045e8b9)) (.fork (leaf 0xd619c31843) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1ea3cc59873)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1be36c6985b)) (.fork (leaf 0x15226444809) (leaf 0x1328b4))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1622b41882d)) (.fork (leaf 0x1622b454831) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1021c437831) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x15e2b45582b) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1ae27c4c897) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xb355f2bc)) (leaf 0x1f22e45b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 90 [89, 74, 26] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 0 7 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1e23a4738a9)) (.fork (leaf 0x13e2744d81b) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e635c69893)) (.fork (leaf 0xfa1d42a835) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x5d03a)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0xe21a433829) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x15629c51883) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x3b83f0700dd1b43506605c)) (.fork (leaf 0x15e27c4888f) (leaf 0x110619268))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1e62ec59893) (leaf 0x1578fe)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x17e2dc5789f)) (.fork (leaf 0xe619c32863) (leaf 0xcf597242))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x14227c4b88f) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1b23544c859)) (.fork (leaf 0x14622c41803) (leaf 0x131832))) (.fork (.fork (leaf 0xae15429843) (leaf 0xea1941a825)) (.fork (leaf 0x1822c4578ad) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1a23346284d)) (.fork (leaf 0xde1ac3382f) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1d22a452889) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1ea394628a5)) (.fork (leaf 0x10e195) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1d239c728e3)) (leaf 0x1722dc5a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(low h 110 [109, 112, 106, 102, 126, 46] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1822f45689d)) (.fork (leaf 0xfa1742a84d) (leaf 0xc758730c))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x3d83f0780ed1d43305606c)) (.fork (leaf 0x1422744d895) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ae34c63857)) (.fork (leaf 0x106a0b) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x19222424809)) (.fork (leaf 0x17e2bc5582f) (leaf 0x14d8ea))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3943a8670cc1963084504a)) (.fork (leaf 0xda1ac3284d) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ce394718c3)) (.fork (leaf 0x340580a012223846010) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1ee39c5b8a7)) (leaf 0x1722dc598a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1c634c61883)) (.fork (leaf 0xea1b432845) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1f63cc698b3)) (.fork (leaf 0x14227c4e891) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1962ac45883) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xba15426845)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1c234466851)) (.fork (leaf 0x1e61dc39853) (leaf 0xf15db256))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2023fc60881)) (.fork (leaf 0x15a2ac5288d) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1ee3bc73867)) (.fork (leaf 0x110197) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x11b806)) (leaf 0x17a2ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(low h 118 [117, 120, 126, 102, 86, 54] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 101 [102, 103, 97, 117, 69, 37] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 91 [92, 89, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1f62fc5d8ab)) (.fork (leaf 0x1b21842c855) (leaf 0xba56d236))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1422644a889) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xf21d439855) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x2023c470881)) (.fork (leaf 0x17a2c4568a5) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ca354628c3)) (.fork (leaf 0x1ca1d432825) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1822844f891) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ba36c6689d)) (.fork (leaf 0x15a2744888d) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xba16c2a853)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1822fc5d8af)) (.fork (leaf 0xbe16c2b84f) (leaf 0xca58d240))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1101ef)) (.fork (leaf 0x17a2844e81d) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1b235c6a899)) (.fork (leaf 0x1021f43685d) (leaf 0x1308b0))) (.fork (.fork (leaf 0xc214427811) (leaf 0xba1540e815)) (.fork (leaf 0x17e2bc4782f) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1a23346584d)) (.fork (leaf 0xfa1b43284d) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1e639c718c3)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x11762726c))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x1ea3cc5a8b3)) (leaf 0x16e29c4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 93 [95, 85, 125] (by decide))⟩,⟨(up h 44 [42, 48, 108] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1d239454869)) (.fork (leaf 0x1b62744d81b) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ba35469855)) (.fork (leaf 0xfe1dc39837) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x640a813024043084)) (.fork (leaf 0x1622bc5588f) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1a232462889)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1be36c6b89f)) (.fork (leaf 0x12223c46889) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x17e2dc4f897)) (.fork (leaf 0x16a2cc52895) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x2023045f8b1)) (.fork (leaf 0xe619431823) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x17e27c4b88f) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ba36c6585b)) (.fork (leaf 0x15224444809) (leaf 0x106e06262))) (.fork (.fork (leaf 0xb615429813) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1622bc48831) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xfe1bc2782f) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xae12423843) (leaf 0x110a1f)) (.fork (leaf 0x1762bc568ab) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1ae2644b893) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xb255d2b8)) (leaf 0x1f22e45b8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 0 5 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x1b617c2d81b) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1d239c728a9)) (.fork (leaf 0x17627c4e89b) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1b635c69893)) (.fork (leaf 0xf21d42a835) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x5702e)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1ce1dc33827) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1f23d4798d5)) (.fork (leaf 0x15629451883) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1fa3746689d)) (.fork (leaf 0x10f18d) (leaf 0x1348b8))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x2023f44087d)) (.fork (leaf 0x1e62dc59893) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xce595242))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1f23646a8c9)) (.fork (leaf 0x2022043c841) (leaf 0x103e00260))) (.fork (.fork (leaf 0xe214426811) (leaf 0xda19416825)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ba344668c5)) (.fork (leaf 0xe21bc3582f) (leaf 0x1298a2))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1622a452889) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1d239452865)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1378be))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0x1ee3cc6b8d3)) (leaf 0x1822e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x1ba1742d84d) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1da3945686d)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1be35c69857)) (.fork (leaf 0x1ee1dc33857) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1322240c809)) (.fork (leaf 0x15e2ac5388f) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1b63346588b)) (.fork (leaf 0xe21b43582d) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x10613f) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x10f1a5) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1a228448889) (leaf 0x114621440))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1ea3945a8a5)) (leaf 0x1ea2d44a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1a631c61883)) (.fork (leaf 0x1ca19431845) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1f63cc718d3)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1f636c6585b)) (.fork (leaf 0x15623c45883) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x3603c0600b11582a048030) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1a233464851)) (.fork (leaf 0x1e61d439863) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x2023fc78881)) (.fork (leaf 0x1762bc5582b) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1d239c638a7)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xb6565234)) (leaf 0x1722d44c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(low h 88 [86, 84, 96, 72, 120, 24] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 1 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1f62ec5983b)) (.fork (leaf 0xbe1742d81b) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1b22844c889) (leaf 0x126e4648a)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1e6354698c3)) (.fork (leaf 0xea1cc32835) (leaf 0x12d82a))) (.fork (.fork (leaf 0xda17426845) (leaf 0x85)) (.fork (leaf 0x1da2c45688d) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ca354668c5)) (.fork (leaf 0x1ce1bc33863) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1422744c821) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1c23746689d)) (.fork (leaf 0x19a2744680d) (leaf 0x10de14426))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xda1ac32863)) (.fork (leaf 0x1762dc59893) (leaf 0x185703604)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xfe17c2b84f) (leaf 0x121812))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x2023c4768b1)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1b235c64859)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xba16c0e81b)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1ba3346584d)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x2023e47b8d9)) (.fork (leaf 0x15229c52889) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1aa2744a893) (leaf 0x118629450))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x1da394668c5)) (leaf 0x3d85f0b816e2c84b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 45 [46, 47, 13] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 29 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xfa1742d855) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1b627c4d88b) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1aa3144a855)) (.fork (leaf 0xfe1dc33857) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x12620c09803)) (.fork (leaf 0x17e2c45782f) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1d234464889)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x2023846f8dd)) (.fork (leaf 0x14224446889) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1ea2f45a835) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xe619c31843) (leaf 0x123896))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1f63dc79873)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1f637c6d85b)) (.fork (leaf 0x1922a444809) (leaf 0x10960b264))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x720dc1a833)) (.fork (leaf 0x1822c456831) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1021c436831) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1762b45588b) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1ae27c4b893) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xb4561234)) (leaf 0x1f22e45b839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 90 [94, 122, 26] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 1 2 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1d239c64869)) (.fork (leaf 0x1b62744d893) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1e636c69893)) (.fork (leaf 0x1ea1d42a835) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x6704e)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x19231c62889)) (.fork (leaf 0xf21a432829) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x15a2a4528a3) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x13e23c4580f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x1da3345688d)) (.fork (leaf 0x1161b3) (leaf 0x18c7112ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xe61ac32863) (leaf 0x122894))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1f63d4798e3)) (.fork (leaf 0x1be2844f897) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1be3746d8cb)) (.fork (leaf 0x14624c41803) (leaf 0x105603262))) (.fork (.fork (leaf 0xae15429813) (leaf 0xee19c1b827)) (.fork (leaf 0x1e22c4578ad) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1da3446688d)) (.fork (leaf 0xfe1bc3582f) (leaf 0xeadce252))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1d22c454889) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x114195) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1ee3cc738e3)) (leaf 0x1722dc5a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 58 [42, 26, 122] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(filled h 38 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(bitC h 24 1 4 (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 9 1 3 (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1ba1742a84d) (leaf 0xc8589310))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1e23bc738af)) (.fork (leaf 0x1422744a88d) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1be35c63857)) (.fork (leaf 0x1021e42c839) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xba1340e80d)) (.fork (leaf 0x15e2ac4782f) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1121cb)) (.fork (leaf 0xfa1b43584d) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1ce39471863)) (.fork (leaf 0x16625449883) (leaf 0x115623444))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x17a2ec568ab)) (leaf 0x1722dc53897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x19a324628c3)) (.fork (leaf 0x1ca1d436865) (leaf 0x124898))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1f63cc59873)) (.fork (leaf 0x1c22844f89d) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1c23746d89d)) (.fork (leaf 0x19a2444688b) (leaf 0x133836))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xea1942a845)) (.fork (leaf 0x16e2d459893) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1e234466851)) (.fork (leaf 0x1e61cc31853) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xb212422809) (leaf 0x2023f470881)) (.fork (leaf 0x17a2b45582d) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ee39c63867)) (.fork (leaf 0x13225c4a889) (leaf 0x13a844))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xb8569236)) (leaf 0x17a2ec5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(bitC h 36 1 2 (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 2 3 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x17e2ec5983b)) (.fork (leaf 0xc21642a819) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1b22644b889) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ae354698c3)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xd216424809) (leaf 0x2023e460881)) (.fork (leaf 0x1da2b45582d) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ca334628c3)) (.fork (leaf 0x1ca1b432825) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1e634c59873)) (.fork (leaf 0x1c22844f899) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x19a2b44688b) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xba15429815) (leaf 0xb215c2a853)) (.fork (leaf 0x1762d459893) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x17a2b44e83d)) (.fork (leaf 0xc217c2b84f) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x3dc3f8780ef1d43385706e)) (.fork (leaf 0x1422744681d) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1021f43a85d) (leaf 0x130830))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x7a0d40e815)) (.fork (leaf 0x1de2bc5382f) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1a23346588d)) (.fork (leaf 0x1da1b43584d) (leaf 0x1288a0))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1e639471863)) (.fork (leaf 0x1a62cc49883) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xee1642b847) (leaf 0x17a2ec5a8b3)) (leaf 0x16e2cc4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(low h 119 [120, 117, 127, 103, 87, 55] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1822f45d8b5)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1d239464869)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ba354698c5)) (.fork (leaf 0xfe1dc39857) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x2402803004003004)) (.fork (leaf 0x17e2c4578ab) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1d232463889)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x11018f) (leaf 0x11161b434))) (.fork (.fork (leaf 0xea1742a815) (leaf 0x1ba3544e895)) (.fork (leaf 0x17a2d459835) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x17e2bc4f83f)) (.fork (leaf 0xe619431843) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1f63d479873)) (.fork (leaf 0x13e26c4b88f) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ba36c6985b)) (.fork (leaf 0x13224444809) (leaf 0x106605262))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xda1ac1682b)) (.fork (leaf 0x1622bc54831) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xde19c2782f) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x10ea1b)) (.fork (leaf 0x15e2b4558a3) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x16e2644b893) (leaf 0x1388c0))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xb1d5c2b6)) (leaf 0x1822e45b839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 87 [88, 85, 95] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 90 [89, 94, 26] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 0 4 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1f62ec4d83b)) (.fork (leaf 0x1b617c2d853) (leaf 0x11d88a))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1d239c728c9)) (.fork (leaf 0x13e2744d88b) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xf21d432835) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x5602c)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ce324638c3)) (.fork (leaf 0x1ce19c31827) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1f23d4798e5)) (.fork (leaf 0x14227448821) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1fa3746a89d)) (.fork (leaf 0x10e18d) (leaf 0x134838))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x2023e440879)) (.fork (leaf 0x1e62dc598a3) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1021842c851) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x2023c4688b1)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1c23646a899)) (.fork (leaf 0x2022043e861) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xc214426811) (leaf 0x7a0d416825)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x19a32c4684d)) (.fork (leaf 0xe21bc3584f) (leaf 0x129822))) (.fork (.fork (leaf 0xca12422843) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1d22a453889) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1d2394628a5)) (.fork (leaf 0x1aa2744c895) (leaf 0x13783e))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x1ea3cc6a8d3)) (leaf 0x3d85f0b816e2c853096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 64 [62, 48, 128] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x17a2ec5683d)) (.fork (leaf 0xba16c2681d) (leaf 0xc658523e))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1da3946686d)) (.fork (leaf 0x1b627c4d81b) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1be35c698c7)) (.fork (leaf 0xee19c2b837) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x12222408809)) (.fork (leaf 0x17e2bc558a7) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1b6334658c3)) (.fork (leaf 0xe21b43584d) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1f23dc738d7)) (.fork (leaf 0x10e1a5) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x2023846c8a1)) (.fork (leaf 0x16228448889) (leaf 0x11462126a))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1da394568a5)) (leaf 0x1ea2d452835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x19631c61883)) (.fork (leaf 0xe61ac31823) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ee3cc59873)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1f636c6589b)) (.fork (leaf 0x19623445883) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x1722dc1c837)) (.fork (leaf 0x1e22c456831) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1e2344668c9)) (.fork (leaf 0x1e61dc3a873) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x2023fc7e881)) (.fork (leaf 0x1762bc5588b) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x16e27c4b817) (leaf 0x12163b272))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xb5d64234)) (leaf 0x1722d454839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 87 [85, 83, 95] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 1 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1762cc5583b)) (.fork (leaf 0x1b21e42c855) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1722844c889) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x1b635469893)) (.fork (leaf 0xea1cc32855) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x5)) (.fork (leaf 0x17a2c45682d) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ca354648c5)) (.fork (leaf 0x1ce1dc34867) (leaf 0x12589a))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1c22844e899) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1c23746a89d)) (.fork (leaf 0x15a2744680d) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x20238440861)) (.fork (leaf 0x1762dc598a3) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1822fc5789f)) (.fork (leaf 0x1be17c2d84f) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x2023c4778b1)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x7a0b41580d) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1021fc3783f) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xee15c1b817)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x19a32c6284d)) (.fork (leaf 0x1da1b42682d) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1ce2dc53827) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1da3a4728a5)) (.fork (leaf 0x16a2744a893) (leaf 0x11862926c))) (.fork (.fork (leaf 0xee15c29847) (leaf 0x1f63cc5d8b3)) (leaf 0x3d85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 44 [42, 60, 108] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 6] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xba16c2a84d) (leaf 0xc4581300))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1e23b4668ad)) (.fork (leaf 0x17627c4d88b) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1aa34c4a855)) (.fork (leaf 0xee1cc2b837) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x11620c05803)) (.fork (leaf 0x1de2fc588af) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1b234464889)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x116a2b)) (.fork (leaf 0x1a224447889) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x14227c4e89b)) (.fork (leaf 0x1722d452895) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x2023045e8a1)) (.fork (leaf 0xd619c31823) (leaf 0x123816))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1f63dc798d3)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1be36c6585b)) (.fork (leaf 0x19226444809) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1622bc1882f)) (.fork (leaf 0x1822c456891) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1021c436851) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x2023fc7d8df)) (.fork (leaf 0x1762b4558a3) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1de3a4738c7)) (.fork (leaf 0x16e27c4b893) (leaf 0x11f637270))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x11a804)) (leaf 0x1722dc4c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1762744d893) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1e636c698c3)) (.fork (leaf 0xea1942a835) (leaf 0x12e82c))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x6604c)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1101c7)) (.fork (leaf 0xf21a432849) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x17a1f41e835) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x10e1dd)) (.fork (leaf 0x15e27c4788b) (leaf 0x110619430))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x1ba3344e88d)) (.fork (leaf 0x3642e85b0b416628849032) (leaf 0x18bf102ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x17e2dc5783f)) (.fork (leaf 0xce19431843) (leaf 0x122814))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1ee3d479873)) (.fork (leaf 0x17e2844f897) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1be3746d8d3)) (.fork (leaf 0x18622c41803) (leaf 0x1318b2))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x7e0dc17827)) (.fork (leaf 0x1622bc56891) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1ba3446684d)) (.fork (leaf 0xfe1bc3584f) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1722c454889) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x10f195) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1ea3cc728e3)) (leaf 0x1f22e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(filled h 37 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 62, 94] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 89 [90, 91, 93, 81, 73, 25] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 90] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x17a2d45689d)) (.fork (leaf 0xba1542681d) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x10e1ed)) (.fork (leaf 0x17a2744d895) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ae34c4b857)) (.fork (leaf 0x1021e43b875) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1de2bc5588f) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x10d1cb)) (.fork (leaf 0xda1ac3282d) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x16e2bc548a7) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1ce394718a3)) (.fork (leaf 0x12e25449883) (leaf 0x11562326a))) (.fork (.fork (leaf 0xee1642b853) (leaf 0x1622bc568ab)) (leaf 0x1722dc59837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xea1b432825) (leaf 0x124818))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1f63cc69873)) (.fork (leaf 0x1822844f89d) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1c23746d8cd)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xda19426845)) (.fork (leaf 0x16e2d4598a3) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1e234466891)) (.fork (leaf 0x1e61dc39833) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xa212422809) (leaf 0x2023f47c881)) (.fork (leaf 0x15a2ac5282d) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1ee39c638a7)) (.fork (leaf 0x111197) (leaf 0x12363f272))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xb7d68236)) (leaf 0x1f62f45d8ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(bitC h 36 1 0 (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 91 [92, 89, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 50 [54, 58, 18] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 128 [126, 124, 64] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 2 2 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x17e2ec5583b)) (.fork (leaf 0xf21642a849) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1722644a889) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1b6354698c3)) (.fork (leaf 0xfa1d439855) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xda14426845) (leaf 0x2023c460881)) (.fork (leaf 0x1622b45288d) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1aa334648c5)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1c22844f891) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ba36c6685d)) (.fork (leaf 0x19a2744888d) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xbe16c2b853)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1558fa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1822fc5d89f)) (.fork (leaf 0xfe17c2d857) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x114a27)) (.fork (leaf 0x17a2744a81d) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1b235c6a859)) (.fork (leaf 0x1021f43683d) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x13a2540e815)) (.fork (leaf 0x1de2bc4782f) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1ba334658c5)) (.fork (leaf 0xda1942682d) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xc611421803) (leaf 0x112a23)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1e639c718a3)) (.fork (leaf 0x13a2644a893) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x17e2ec5b8b3)) (leaf 0x3d85f0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1822f45d89d)) (.fork (leaf 0xc21742d855) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1e23b4728cd)) (.fork (leaf 0x17627c4d893) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1aa34c62895)) (.fork (leaf 0xee1cc33857) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x17e2c4578a7) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1b232462889)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1f23d4728d5)) (.fork (leaf 0x16a2b4548a5) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x14224447889) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x1be35c4f897)) (.fork (leaf 0x16a2cc52835) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x2023045f8a1)) (.fork (leaf 0xe61ac33863) (leaf 0xd259d338))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1be36c698cb)) (.fork (leaf 0x19224444809) (leaf 0x107607262))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xde1ac1782b)) (.fork (leaf 0x1e22c4568a9) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1021c43786d) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x2023f47a8bd)) (.fork (leaf 0x15e2b45588b) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x16e27c4c897) (leaf 0x11e635270))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xb2d5e2ba)) (leaf 0x1722dc54839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 90 [89, 82, 26] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(prev h 0 6 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1b616c2981b) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1d239c72869)) (.fork (leaf 0x1b627c4e89b) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1e635c698c3)) (.fork (leaf 0xfa1d432855) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x5b036)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1d21a433865) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1f23d4798b5)) (.fork (leaf 0x16629451883) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1ba3344e85d)) (.fork (leaf 0x15e2444788b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xb215422815) (leaf 0x2023fc4087f)) (.fork (leaf 0x1e62ec598a3) (leaf 0x15787e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x17e2ec4f83f)) (.fork (leaf 0xd619c32863) (leaf 0xced96242))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x14227c4d897) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1f23646a899)) (.fork (leaf 0x12622c41803) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x15a29416825)) (.fork (leaf 0x1622bc568a9) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1a23346288d)) (.fork (leaf 0xde1ac3384f) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1722a452889) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0x1f63cc6d8d3)) (leaf 0x1722dc5a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1822f45a89d)) (.fork (leaf 0xc21742a84d) (leaf 0xc758723e))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ae34c63897)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x15222414809)) (.fork (leaf 0x1de2fc578ab) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3943a86d0ce19832c4504a)) (.fork (leaf 0xfa1b435865) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x15e2a4538a3) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1e639c728e3)) (.fork (leaf 0x1a22c448889) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1de39c578a7)) (leaf 0x3d05e0b816a2c852094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1c632c61883)) (.fork (leaf 0x1ca19431825) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1f63cc71873)) (.fork (leaf 0x14227c4e899) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1b632c4d85b)) (.fork (leaf 0x19623c45883) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x20230440841)) (.fork (leaf 0x1101b1) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1c234466891)) (.fork (leaf 0x1e61dc39863) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xa212423809) (leaf 0x2023fc70881)) (.fork (leaf 0x17a2b4558a5) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x10d197) (leaf 0x12263d272))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xb6d66234)) (leaf 0x17e2f45d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 87 [85, 95, 119] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 101 [102, 103, 109, 117, 69, 37] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(bitC h 23 1 1 (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 1 7 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1f62ec5589b)) (.fork (leaf 0x1b61742d81b) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1b22e44c889) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1e635469893)) (.fork (leaf 0xea1cc2a835) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x7)) (.fork (leaf 0x17a2b45288d) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ca33462845)) (.fork (leaf 0x1ce1dc33863) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1822844e891) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x19a2b44680d) (leaf 0x10e615266))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xde1ac33863)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1be17c2b84f) (leaf 0x121892))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x2023c4748d1)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1f23646b899)) (.fork (leaf 0x2022043f871) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xc214426849) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1da3346588d)) (.fork (leaf 0x10216d) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1622a453889) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x1ea3946a8c5)) (leaf 0x3d85f0b816e2c853036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 93 [85, 77, 125] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(bitC h 53 0 0 (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x17a2ec5689d)) (.fork (leaf 0xba16c2a81d) (leaf 0x11f80e))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xfe1dc33837) (leaf 0x12f82e))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x14620c11803)) (.fork (leaf 0x1de2c45788f) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1d236464889)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1ca2b452825) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x2023846f8d1)) (.fork (leaf 0x16224446889) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1ea2d452895) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x18e31461883)) (.fork (leaf 0xe619c31823) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1b634c6585b)) (.fork (leaf 0x11e23445883) (leaf 0x10960b414))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1e22c456891) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1021c434851) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x2023fc778df)) (.fork (leaf 0x1762b45582b) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1de3a473867)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x139842))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xb4d62234)) (leaf 0x1822e45a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 1 3 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x11e80c))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1d239c54869)) (.fork (leaf 0x1762744d88b) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3a43686b0d41a630849052)) (.fork (leaf 0xf21dc39837) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x2102202402803004)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1a232463889)) (.fork (leaf 0xde1b435863) (leaf 0x12681c))) (.fork (.fork (leaf 0x2782f03e04007a0e81601c) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1c237c6d89f)) (.fork (leaf 0x15e27c4780f) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1722d459835) (leaf 0x18ff1862e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xd619431843) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x1f63d4798d3)) (.fork (leaf 0x17e2844f88f) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1f637c6e8db)) (.fork (leaf 0x18624c41803) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x620bc1682b)) (.fork (leaf 0x1622bc56831) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1da3746684d)) (.fork (leaf 0xde1ac2782f) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1d22e454889) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xea0f41a833) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x115195) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xb0d5a2b2)) (leaf 0x1822e45b8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 105 [106, 107, 109, 97, 73, 41] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 22, 14, 62, 94] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 90 [89, 92, 26] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 58] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 0 2 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xc217c2d857) (leaf 0x120810))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1fe3bc738af)) (.fork (leaf 0x17a2844e895) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1ae31c4b857)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xc214427849) (leaf 0xda1341680d)) (.fork (leaf 0x1de2bc5582f) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1131cb)) (.fork (leaf 0xfa1b43582d) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1e6394718c3)) (.fork (leaf 0x16625c49883) (leaf 0x13683c))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x17e2ec578ab)) (leaf 0x17e2dc59837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ca324628c3)) (.fork (leaf 0xda19422825) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1e638c69873)) (.fork (leaf 0x14227c4e821) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x15a2744688b) (leaf 0x1338b6))) (.fork (.fork (leaf 0xb215429815) (leaf 0xbe15c27847)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1a233448851)) (.fork (leaf 0x1e61cc31833) (leaf 0x12c828))) (.fork (.fork (leaf 0xb214424809) (leaf 0x2023e478881)) (.fork (leaf 0x1da2b45588d) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ee39c53867)) (.fork (leaf 0x1422644b889) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xb8d6a236)) (leaf 0x1f62f45d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(bitC h 36 1 3 (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 2 4 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a8434d427b836a09ea209c3ed07d20812208c3eb0a420f72206c6e307e5102e5468bd7151110264e289c703ed0fee22c850287f326744d18b2887ef0de41bd81f487e71b0c4e3869a87e31d4c5db874c87af2c5c29580a104550f5644583d19426277a1e7c37706ea07d21e5c2c7078f0d941b081f486d30dac1b481f48783138425643bf866a0cec10243bd9f3e3eba14fc29f1bf50eee14f8df8874b0a7c6fb43a3853e37d21d0c29f1be5088e1118d0a872f088c684438d8446341a1bfc2231a090df61118d02845308a467e4367845233ea1a5c22919f10d261148cf6868f08a467a42438486337a1a0c24319b90cfe1218cda8607090c66c43018486335a17fc00b199d0bf61358c8485f709ac64142f984d6320217bc26b18fd0bd60868c6284bb097462942f384ba3142131c26318890a5e1318c42845b30d414b822d184d0ba614b8c2285cb2c4444c42dd961a1ac2168cb110be90b2e58685d685932c342c8405d961e0172026cb0b00990b1e215841a858b0dc40fa42c389c20afe35e8750857b2c7426b82f106510aee342868716510ae64448a1313c10ade4448a13116101de03b81f4856b084c2e7890b0b890ace7078e1105430bcc58e429f9bde00046f84269862a00e418e425b96261c6c5cc871884af316c04c8c5c814717cc0518b168487334c10a8cd4845333c467986c8844f33845ab8ce2844b3434687813182622c4c374422399fe0864680410f998633045a88c9e8017002c6588cbe80170a7c087826b190e093463c826918d2097462c8227044a08a412182570446002c7d68fab17d1002e0058bf68447088c602425784ae303a121c243183908a61148c2c844b089461e422784b6312a087c26b049a043412e8263193632746458c8518ea31dc6368c6518a63114150822d044e30946138c21182a043c60942a1986a198c618429f84d609340868cad195e327c14e8c97190a31dc6318c5b168e317214ecc9f19122d3c6454297852e30441078c12852f089c60a426b98f6085c63e424d821a09a4633410d84d60a5c126822d044e30dc61c8c31184a309c6108c15021a304a14bc263188d09ae12e8c5484d309a4131825b189109a612e8c5684c730fc0018c4084bb31341098c4e84b708941268c3a844b08a41128c2a8453090c1148c1a8487095c1218c0c84af095c12d8fab1f522f9a12dc00b17e9095e1118c02849b08941168c28844b08a41128c188453090c1148c0a8487090c1268fa91f4e2f92126c00b17e5090e1118c00845b08941138c16844b08a41128c08845308a41168fa71f4a2f8a116c00b17e108a61118bfe844f0894603822704523e8c7d08bde8453002c5f6422784462fea112c225044e3e947d18be0844f002c5f7422597fa088e5878bf880172c2c5f5400980122e5c005422180122e54005421f80122e4c005421d80122e44005421b80122e2c005400780122ddc0054005800a2ce40034219800a2cdc0034217800a2cd40034003800a2ccc003400180022cc4001421580022cbc001421380022cb4001420f80022cac001420d96222c345924205961e2c2c59141f7961a2c4459041f596162c3c58f41f395d6002a0f8cae7001507be568800a83db2b2400541eb949a002a0f4c9b10015079e4d6800a83cb22bc00341e1915a001a0efc8a9000d0776452800683b7228c00341a59142001a0d1c89f000d068644e8006833f21dc001419d90ea000a0cdc873000506664388002832f21bc001419390d6002a0c7c6df000d062e36e800683131b6c00341878db2001a0c2c6d5000d060e369800683031b3c003417f8d2e000a0bec60f000d05ee306800682f3182c00341718c0e001a0b7c605000d05b6301800682bf1804003415d8bfe001a0acc5fd000d05562e1800282a7170400141518b7e000a0a7c5bd0005050e2dd8002827f16dc003413b8b6a001a09bc5b3000d049e2d88006824716bc003411d8b56001a08dc5a9000d04662d38006822f169400341158af2000a089c577000504462b98002821f15c4001410d8ade000a085c0070ada0012084c0070ad60012081c0070ad2001207fc0070ace001207ec0070aca001207cc0030ac20002077c0030abe0002072c0030aba000206fc0030ab6000206ec0030ab2000206dc0030aae000206cc0090a9e002a06bc53d001103562748008819f139c00440cd86060012065c3010009032617f8004816b0bf400240b385f60012058c2f9000902be17a8004815b0b2c00040ab85920002054c2c70001029e1618000814b0afc0044089857a0022043c11b0009020e08b800481030454002407f8226001203ec111000901ee087800480f3037c000407781ba0002039c0db000101c606b800080df02d4002406d81620012035c0af000901a6056800480cf02ac002406581520012031c0a700090186052800480b7020c000405980f60002028c079000101260398004808f01bc002403980da001201bc06b000900d603480048067019c002403180ca0012016c063000900ae0308004805300b4000402780560002012c0270001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x171610985c48e03207c58c46ef90322c62374c81516311496004854c867f08e4128852484c70cfc1318ccb198219fc66142639962098a36fceb30aea3ad236ecb19102e2efc40d46db963220bc2ce416182c22c4a36ccabb0f1e181236bc82b0baa193a36ac5890a591b4e6a1875f1a891b4623081f48d9f00242a642bf8eae0afa305c3f10c161d6c10646998d3230ca131c26319711a3e3478f728d9b1a3c7b8425784ae317a344c68918dd1b2e0218049062d1a1606181c10d091ae6731833d1cc91a1610983650d091ade6c987dd1b291ac675989471d6902ce18a80b3062d1abe3b281b1041a001410246a79baa07646e946a19b42368c6c98d951b0e2dcc6bf469d8f8e2c5a20cc419169a108a32bc851102918e600083590cc5164e317881489c3138458e457b863a2cf418c44e588260d5c21583b688832a7454b8b28887f109c220842286832c64097828304f10cb658b85f1087d0bfe26f8125095d0ab6571859283b3215c58c82ad10be2c5a0ebc1d903ae07d217ac5f10cd10a76363874884d704bc139424d8b3e090e1968b1c8453083c2bd40f581ea1abc589422789ca2c5a112c90b120e07da111c3eb07ce2c9a086ce63069a3992005c2270682088c114825d19de090c17a822500160434126826b199e334414e82ff1916330c31c8c5c85ff318c63b82ff1916330c32b8c6c85ff32146398c83193232a46588cba844b089464982ff021e329217ac2ff021e0bd46548cbd001633421a0c1351a31089e6968d2b0682346c1138d1c868309746758367072e0be609a8d1684bb0d0417c8263197a097417a8caa85f333341318cb11971098e12e8ca7194a0a741168c8e84bb08b41128c94845b0be434e86a104ba098c34c822c8d43095c630469d8d1231c234ccc310b3e30ba34bcde1000e378a34ace1d000a387a349cee7089e3ba2348c6911e8a28d47a3469196263d142658f468d1f3dbc5518f6c85fb3e3c1108f9085f73e5c0048f9885eb089464c82fd0d12093463a422585f6089412b82f4844b1a2463941359a1a04d4686822516321bbc6874135962604d4687422b84562c5a346cb170d8e21343e7468b8936114c542468998d6028c6364687962e1b1c426846c8d0b023c042466b86b20b541db46678afe192a332ca8d151e246c24d466385d60b3232fc9090bad19762c2871c8cb71af43a7465980020b5c16646558ba21eda309c6130afe15ea31fc6c901461f14115463b8bea183e308861303ed18364f08bcf13c5182e3a481810e99091658b82330456027c102824504822c9a304cb1700fe181e04f82048c0b2a145e98a8c858b0db41624235846a2c5a301c06f00d607f2300c4d7095917fe428866881630f6405883de8bfb1c5c589413182621bbc58c45f58cda05742f9c6790419178e0db81b903e9175e54f89b7151d172625984bd164d170e260812b094917065a482008b7f08e407682028b7b145411e81fe8b77041411545b78372021205ec0b9017a07d22dac47308e207d22d9cb1d089e0cc20aec66d02ba19a22d8c3bf062d16be285845d0a0516b611c823280ff08ac118807f0b5708ec10245a98d1e1a4459445a7942a28445078a13041a1a243458b288b4b3ca450b8f2a8b4707f45a1820089d714ac27545a180fa0812229c91d08a5167658c86eb0f2e205a2cac8b303ed16467ba85371eed15ce58c882f0ae5163e3a88b9f0e9d15e658c884f0f1e206a2bbc82f102d15d64a8894d041915ce58c86e50c2a214426645718a360eba195c32b163914e64d385388adf35246af456d9b2608fc6ca456b8cf619f429a456996321b9440f456788ce135c2514565829e05fc0fb4563962e21642f5879509a1158658987570dc61a7438c455f912e07da139c27316311576351869a8a73218429c455191e215422adc4a3171a129a161c4df058515660ac816f0cdd155e7ac821d1eb509ee417884304f62c642aacb7104e5154e35181f688ff05b423f43ef9d660fbc75a45518cfa26d2246c82f0919153e5448bcb151d152e20e8b850831151e7438e9a8a8b3bcc10d8ef48a7f3de429f454386de1062292c7d1162d147e31d863f0a4a147a274c4e91f0514fe2748f808a7b28445078b28889f113c58e453b8c2e193220fc6e30d86107a29ccadb15e114d655a8aaf1651125e42c885110c6125c58b452f8a4a19ba13acb1904ea2dbc138452d905e18543264525973e19c228fc63b0c7e19ba28ecadd156a2154578451394062f7450344d189a22c5a288c6110b89141e354820c8a0b2c7426f832c8a03171c0fb44fb8f021a6a267cac3099d13be37288450eb21d42276c7590eba2ca2275c1bb0a0513a67be821f1efd139e3638a0089cb216426844e38f321e5c0fb44d988122a12268cabb099f1b1c3e3449592321252266c8191796207a255c669175619aa24ec8510c2a19a224dc7950f2607da24cc82f0c2a192a20dcb870835125e58c81d104e1125648b81f689272c5c3e88bc90f91123658c8843038609ca245c74917761d2a242c64b1756192213dcb19108609ea240cb130e2a2eec389447f83ca0832225c82f089511ee4468a9f13b911e613a8b1884e309c458c446f90a22062236cb170f1e2aec3e34453923607da228cb1d065e2e04195432f865e2c72225c9850c46192a21fcb17157a1f1a20fc2150f0e) (ReplayFast.packedGroup 6 0x193a435c9e513c62224355820c90d3278c0ef89dc90cf26e44dd81f690cb220c3a14863897220f242fc52b0a6e2a120e6c1cd01c121760fa85e301c1216e5098a150419215e09e8125162604c42bb419196260644021816290932d241da4847962e08cc5a58234908b143c5518a86807702fc01d483d894a2d9c25646d188be1b42412c847104a1332419c2d5059920c6287808f075d208e4278b16903f0b64166418d831a0644102481d85be131c18a481b8a16140a045c0a1011616a240cc295050615e240bcb130522039c0b0403b8076050401748078c4e1712402c9bf138207da0e4c1c901ce07ea400c19b033e28023fec3ef1d811fde58c86e510521c2231bcb190de618dc37447f58972115c30047f385e63aa23d9ce8f1d511e067478ea28efb39a473f477b8566394a3b9ce3d1ca51a5e71e8e588d2b1a5c34a476f9b3236ba3b6cd991b691dae1808d828d4f35b46c146999ada36220e7c1cf1abd02e605c8d3a8d23348469d43a1817234d21a4cd211a690bce17987811d210bce179877d1d010bce179877b1cd50bce15986a71ca90ace15982f306920e8470242b3856638fa179c55105e61dcc6e3455186fa1dbc6d8437d868e1db46cd434786021dac6c2430186021a646b74301839e1a446b041cf826a0df46a5413581720d1c69b40b9860204d4691408d931a086c2a84085842602e404681cf01091abe3b181a90d5d1a9658c86f310a218ac40a44fb8de226ec10a86c30d4a13ea288c9190b96084c3c485ed0a21177e4d585de8eef291c45f45fb958e17ea359cae511351a3e57287768bf32b942fc468995c61aca2eccae30bb115065718a3a877b2b8c4cd404f8a82013a116c22d0f650a5e1168cb5052e1a246644301845a0c041de8cb68aaf155c34747af8aae1eba349c6930f5d1fc67928f368fdb3c9c79a47e99e4a3cd23f2cf091e311f8e7848f168fbf3b5c1d247dd9d623b1a3edceaf1d8d1f567588ec48fa33abc76247cf9d0e3a723e6ce5f1ce91f2e7308e748f93398473b47c7871a392214fcdbb053d1f166de829e8f7b36446d247b99b22369a3dbcd671af1002e0058d568f6b002c6aa47b3996a0c02116c7b3045a32423d9cc8d19450bee7c382fa872f3e1417d43679f0e3e2a17ccf851f15097612e8d3e85d3097469e400b84ba002c6a0426385d2349212ec7b305f20e5c1b3826304ba33b23d9c2e91a511ec61748d2685f73e2417d44e99ef613a2347cf6b0d1d1ebe7b4868e8d9b3d9c36647ab9eca1b322abcf430aad1a4e7a085568ccf3cf433343bb9e760eea1d2cee507490e8e77183a28a8b3b842a286931dd915162a28ef88f0339f43bece670ef73944353c2b31c750e36705838c86ff38241bf434b9c0e0d2a34ace0306910ace1d086a70d2a38041598e128d2b1a5471046a79c5638b214fcdcf053d0c0e6e5830285ef372417b46979b8a0bca1d0c77307421a5c6e186a71bad1a5e34b8de48ee736b43b7cd970edb36043b5cd6b0d333574348cd4706fb34cc1a3c1351a3d0c066638296826b1a2409a837d068e33946628300826b04d4688468999660ef66468ca084af308412b42fd983e095a17dc3bd05f60bf47ca42fb85f63e721dec3bd0d120bf47c9468985f63e6a2abc5571eae1a447a645578aae3d82333c6671eaa1a447a546678aae3d7a1ddc3bb1ea61a447a443bb8aae3d721d2c3a50d263bc21d2c5451df90e8e1d186931ddd0e8e2a28efa871b0e341d182b31c350e8e34a8e28871b38ac71a437f86fe0e341598e18871b1a54713437f9c5638ca1a5c34b06fe0acc70b437f8d2a38921a5ce2b1c610d261a4834b056638521a5c6951c450d267158e2e853f0a7c1a486a71bbd0d2634b8dec86070eec18186a71bb90c0e34b8dea85ef0e9417b86a71bb50bde34b8de885e70e8c17986a71bb10bce34b8de685d30ba41c6826319d20d2a174c1351a290a5e14b837f06920c0c6734297826a344a12bc2f70d12095c179829705d21a62331cf4f09c23d420f4caa115262a8c54c81fb1652026404b865303d2192a144c28505060a243338b1280ff01fc58b407795c22c6425384ad028e01da070c21502720404070465b8eae196a32ecb1910a2164a309c0010cc51706589875b0cb9152658c8ae10b250a6e11c80ed0b8216fa110c221053615222dbc20f0c25157610a855c8b5b084c05080848b53084c2db45a7962e03ec2d64539941e28442d485a68013002429c46358426144228ec0090a390ade00282b687e708541f9440d842a103215ac6350f060ad22a6c4db001211242a647678c9a2e8c32941658862088425e854882c72c4c0b18b5302c9107e4e3841e899b133458c40b7842e02da3a3c7cf162d1d163e48b168e3b1c745894743800221ea39ec21d14a9087e10f8ad28e630014458472f84421522396c81b16311c9640b8b18859b000416642d181460b422dcc0030b711c8e10a80e088ab086c22a46e184321b82390c213010900be107802e860b0014182411f8432047a278c21d09e105a60b48b128e3f058c5894075800601d20b3c16716251a6e10a869a845f08bc58b423184622c5a160c007058108ce1198b168e331c6458947138e262c4a38dc71b16251c5638a8b128e2f0884574433186622c72388c32916391c3e0048af08e13207458c427784ee2c6213cc2791631))) (q (ReplayFast.packedGroup 6 0x2a963c28aa515212bde4ef8bb313c92bd63c78abb15212bce5138b2895e3225c3a14aef95422a42576c9bf15cd2bae073829103f52ba621d88c295cf22cc43241af826212a20d5c1ab035e088a14cc29903f5275e0fb880513ad1fde3fb8b18889716242254ae5909a18da571c9b715722a423fbc84d0fed2b7e1d983b7011e0b540fa48e78c52239a472cabb150912c625888e495b310f41ab842295a70d5c060844513b121266a18d45035206c4102466b86b20b54424866a8be719dc2f9408182c2020438f466595761992568c1fb010607fa567c2db06390bbe1ac82ef10652b3658986ad146a1c52456c85111592b2e51a84a6943b076433744d99576136250dccb1021d0eb61d68b83075d24a628783ae88df18bc23749079632188c57086dc8fbf185438046638cc6286c50e8e731d0a39b449447b18cc6241a34aca1b0fbd0eee33183ba8a8b286c2a242fd85fa1ec2159c93d0d29095e17e893d04ae0acc72c434b927a0d2a1bec2fd04ae0df46da437f927a0dfa3e3c93d0f8d0ba617e82e884c70bf413140b984ae0bf405c425d85fa0972179c257127a0bf41798ea28ef7095c17e893d0ef51dae17e82570ed50d1e17e8257068d0e8612b82fd0741154617e82570aa12b2612b82fd06fa36ba0e7c2fd04ae073a09ac2fd04ae04d2087c2fd04ae043a180c2fd04ae0c046c447b780161eda3f9c2fd127a095c3f946938cc61a4a2abc6630aad1ebe33187ae8ccf198c33347e5943a1f923f1ca1d0fc50e8e50d83a2874b286c76c83a4958f28747824ac1943a3c1a30dc61b0c3e07da4cac9950e2d04160828722806f058401b81668caf195c58c4ab7963212e413984a5018603143684ab1826204bc5894aab828a051c0fa4aa78ada368253ac0ff0b3217d24afc95f12b62a3a2e0cb130b8216143ad8a74953b1e2c3c6884d0d8e20040fb889d02260a7254dca3b08aa2c9a54bcb13051604bc0b04a95921a243c0fb4a819576266e54f899a94ff2c4c38e8a75976617f2538c4df0282128a535c1d910b208c2533cd9304aa365252fc78f157a2a1252ecb1715761b1c3a34a55998619fc6604a539912186464542979d160fbc14b4a5181ea1ab4101481596321e3c58c8579109e2ef440a4a4f936e216c4f14a4d900a1ed40fb4a4b963204f415482789493222c1064a4784ae0bf409a856f0da52916260812f148712945c784a694770cdc19c8b26946f130409284a892b3146c4ac4a2b963a39c435c4a259cda1ae2511c74517821a7220ec4330837106c20e4a19888a0d5c1ec47b5953e22144ee400b85fa1ed45118d2f143e28640054a2385d2002a50fc1951a35287677f89bd1e010bf667080f519c5095e50e82570b160bf250ecb1305fa012c12b4a1b9dba10f476d4a1984c60972316c12f09ae12ba1b8c62d0b360dc24f7c6d31a3927b622789a507c508a6316859b045121f643e88930e851a0e3418a0893b310bc21249d7910627724eac6290c5a07da4e9c66f023219a24e1c6790b0e23b44dacba10c9926ce33d867d165126c633b85e70cdd26be2228b1c8c6b17ac31a44859076162424249ad962628c4356848093570b644d1c2ed059912ae2f884aa810b0284042468383b62802340c6830d022ca24cec12f0976129220cc445083124a67418e991d5624a2457c8af162d266e4db8a88915f2aec45743438686081249dcb19055224ea4cbc7570419256604b89588a2f364c3f38d94898b131428b872e852f3a4c116cea71d79043e116810f052d263e736898d9c82395a3b4cd430ed235120cacd43032a35121ffceb307fe3ad24c3c6bd1412062c3a849839e1e3c7a4bdc8950419046e14e86c7023525de6a187651a8925b66b48d708d772c5c35d874703121d424b3c15f0419256607981fa92a3143428141c19b261fac6ca41bf837e07040fa494d9a861d8c6a2411b82361d42494c7dd0ffa1f7c76987e3074624a24a3c0a307b122be58b87d7115d1a6e34d81f6928704c4589493f9d563b0209fc13f023a1d4a49ecdfd05c237fa49dc13d04e124e626b84ac82471c54091871a926b047c10249298fd23c1c4838f1312173c8479849078d26199c27487ab05f214fc1cb48ff8d5a1c4a3ecc7d9041923f61578b2691f31b8c37381f691eb35c46c3457d8b9617120c3c9dd030e27920c7c57d0451060e0c781830e8d23c63398ba70cd923b62c386790ca123ae25d84a491d319dc2f4866e91cf17b42e248e589a612ba471c9910b12175441d864a91bb04f425148d7827a137c25148d5962e1b1c2f88ac30d3922ae41788aa824f04ec093864c90d7216c43548cf89822c4c3568a3513c520a64148568919302ec05f81f4918f25f44c4853c918713040228314917f08bc5ad8230916307dc44e8228915f1afc3a348ad905222ae37288209153138425348a7937a226a452c6f5025e1ba2396c6e9177a1cb2451c5810451228604585e303ea01c40fd489f962e08e407d8846913b1bcc37881f691371bd42524899825607d2448c53910b616143b3488f814619a2443c2a904f921ee37686eb03ed21e62f387e10e89160e383870d13b90dc62c1822881170dc405d808a90ef2c5c11d809f045d21d6317882b0cee17444c2864e82f3057c0bc866e90e72ab444689de90e31bac2ae486f8ba619dc327486d8c5e26042e98677105e) (q (ReplayFast.packedGroup 6 0x315658c87850db9314e17b8d9d1b650d661ac81f4970701cc11543db87b22e0c1ed4c4d989a2a12628c1b504f1313e1d7806b076d0bde49e82f6856724f41594303927a0c0a3e2c93d0f890a7e49e829e8ef724f43bd43dd86ae0f641ee8447044531365e28a8e98972a4c4d94c498c2e26144bc4c4795462a3a622c07d00f6059a621cb1710b21b1c2f38a22988328fc0044c3f96321bc432e445788ae12ec254405980b2016c1ec4c3d87c601941ec4c3b88560d5c21248878506221a61cc9910b12192a61bc4df0ab530d672e8a2a98672b844898a8498632c4c0228a96985f1ac474f496d9b421a8435b896c985b1434293836f0386140a615c51b03f5302e5518aa103f52fee2cd8bfa97b3130c25c860c9407130409784a48ee3350c3b88d44940315b46ce418b8dca302c44d41238246062c38d45098a121cba414ca0117b2280a3fbc779163221343fb8bb1105130a642c86c70fa504367318e65021a0d0a613ca9f15c5309649c8b630acd308e3a987510b3e13843884c21852a192a60fc0f5136e11ea60ec005041922b657087851159306e10081fd052a02643254c15967a19243198c14983317b43344c1795c2138c5714c15852a09da609cb190f1e2fa2608c59b175925ee4bd8a0a981f130409784a4981b037407286e30d461b045fc4c0b89822c4a2aec9c10ab9141658e83bf0a0930265708af4980f08f411b8b26980b08641df47878f0e1e240fb4c038eae1b82600c37315092ffe42382390c112e665d48b9910dd24f66e082951b7d097649e825d16d634e212ec25d1aa12dae6a18d4516d634ba5fece7b06e639e25fdc61f11452fe6402869a97ef2ac444d8b1897eb04dc1064bf395462a7c1d94bf1963a0b9c1f180c9065d2fbe27084a2811307ec04481fc820b06dc235810496db025c14881fb03f32db40fc4bed806200ac0b44beb89c2135c5044be99632213437a86e897cf12e416b8314831f22d40c7493988ce24e25f2c9df179a278a5f1c6270c5607da5f0c5cd0b892d1e10285ab012a019e033806d168e02da5efc42b05be09a24ffc357088a2ed20cacd1d0d222c4c6a68d4f032a34bc1a4488193fe3c6a2aacb1901820a2c23ccb190aaa11e2112c881044a1d0a0d4cb1301da06a40b34887836a221a5eac84f0c2a19ba5e9c61510412f3e75e8ebf0d623a7c3c04bc196261d5c354871a977f08045988087077d2ef62188b2697772c6414280c104e52ed62158422975b216414e441d818210725d4c5d30cee1942524ca9f10b6293c57e86a9149111a6234846b10852d261008b4904052dce4848b72876b0ed45a483b696e72a7c3f24b61909e1ba23dec4e10ab51ee63de87b91b2636546c58d7f16e635f257ccaa113b92b064bf890912f105be326816f0c9521e60088017058a0bac22283d88fcb2a1c5e48a8e82772b84139411d8276047433847e393e22c5c29e885b13ea21e234ac6950fc90e961d287e486970e943f142f785ee0d2a174c2e91aa124f612e8d528fcb2b043f2454595823c521c6c5451d723b421bfc37f127a0e347254ac786fe391a520c37f1c8915162a28ac687473b541d1484381862d8214ac29510862c4a228c45115f10ca658e8a09140a2904150832896bb03f45ae487f912621fa5d2c1c511c9207e0fa86d1103d2e8e14280c1027a221a4d5c36113552a964848aa4955b26445564acd89822b323efcb1910a21f7a1b8c6e706e129d607e8a74919f111421047838972233a2e7c7830b9e201a412c8251631245654f89b7150d0bbe23482ee8b6f166c2db48e7922a239a576c91b15d92e8622f835905b2184a262c43909892e7626e82af0d9d1cb63968b1885970264165469185fa1a42511ca23162d2e5e55c8a8e972b2c4c2c48a3109012e4e2c2885a97232af45454b8b88d211ac0fa4b878f0a2a1a5c2c4d309b62d92552cae115492ab62ea888d155a24ba5c0c62316ff21343c788aa96fb241455c899a96ef2ae42054b75897212925b8c46913452dbe76983a296cf13243974b65850e09fc5934b61818a07d25afc5890b160c525aec85b0d56277a5acc98b0a792d5e341820c96ab28ec18e446588c611940fa4b518d2a1f8a5a7c135039e15bc0ca8d2e968f018403181fe968b3af45a1cac71d9e151245fc8bf162d01b6035806f03fd019e033806d03fd2cf63278b990ca1265e3ad899696771e343c581f68317062c1064aa995521c5a43fc86710fe1d0a1e4c3c91d3d2ce671c88d28b2b22d42ca46038192180c1024b37930225e259acb1302d22cfc0b3462596321ba45d68708825b18946458cb1021d04a6094812d03e92cce0648204966307ec0348200965f2c5c6be86b7165b361c6ce4b2b954227922d5c2390b552c961b18b238a1e140a267c4cf162d2c86488891503ed2c7e5508a4e8d43368c3508d7d1b0d16be1ad852b0b5d2c6e4db8b1590b62822588cb1d04862dfc195481f85d60d6440f4b0f9572175a28bc51703820832586c9850b121932585c43d130a0c6a2dbc6e70b6d16ee58b85330b7511be2378b1896130c645bc83168d9702cc3658204960f2b04789482d905a28b438b4b0596f20eca4edc0f513b52c0e1ef8b7f07b915de58c887b0aed2c0615082f115ff282c5db8a0495fb2a7c4db8af695f720ac2ea864a95cb2b9458c4af986560cbc27082a11401) (ReplayFast.packedGroup 6 0x2e262800b1ace35ea3f9cbfd098a294c49e87f289d31644274453f8b2214fa5aacbfd1d052cd62628d64954f13146b14a8397fa3a12065c31d04d2032c2d549e794f2279c18e4a799322163432549e7887a321a4b9c32106391f6635e8a1517a110a62148b548faf1f5c3ec495f887a0c52461c433118522662b68d7c8f7b2c4c0768b35010e08023d2cd9f1ad21a9a3b6c76d05ed1e865508b868f2303ac615472b954611f444689e48e4f2a2c5ed8c00889b113429246cf81e630aa2c8c5911eea2b147bb45918b222c5a310cd8d0d4116b644e8851104109563278b9b0ca5094612a8251040913166ac81bd1ab5124e260883c838b2c5c6bf8d8b154d06f60e28b190f2206f458b44439cc60cf4732431780860c5a208c6c9108d0f462988524814b0c8c18e405380a6029217fc52b09250a2e021833b16110a1602185b081e31c9c3958682814b27fc58e409d960e3c82042c04b062901de50989e480a707940ef808501e202940f0809d0516014c07a8076832726cc41c8b0c82ff10ec6404077942628c44f3405383be02740f281e1010a0294078828b037a001458e8a13056e28c4150889313ce01dc54b81bd15c22c640298097050a30aa029cae116322c7454b8ba102fe12e40de89850b1223bc45a897303ee1594109864b15560a5402984a480ef2a3c17f819280a7117c58e84b90a3610440fd8201098a0cec04786d100ee014c26d84d3065e110c603428b837a0014589828b09820f4458c8bcb151e2c740c9c10901fe042c50982b70542225444981928a1b04cc44c43d18a1a2c4a078c0a5010a02740de81df000a03c41e88a97142603d45898aff13ca224c26585ad15c2143458c45ad837a001454782ff0b5a2c6437984e28b5b06f400282ff16321e6463e829508dd14360978283006e055614d8c7a81e312e458e80a503be02740de8155047203c428d81fd011e14320aac51b02aa029404e8ae1163206f4002862117be2d1c10280950d9e10dc5708b19174214845c2855b00ee097c1ae85ac8d9f0b7c18e8337067214c42908b648c4306f40028bdf168e08143108095037a13843de84ad028e097c368809b06ba1c82310c6830d921b1c43b450d82aa2b8458c8ba118fe003c633428d8ede0aca0aac0a5010a02740de81df000a2a3c286815515fe224c1468155010a2a3c052809d037a077c002879905fe2c62146c2ff1632227423782950822006400d828c882300142d58b4701e20802146cbdf0409055608480ff10b5029608480ff014a1e1c449885b15fd012e2c5804b1625029658e820f0f0a2c640ef80a502aa077c58e8ba10f4e0f420aac1df02aa11843d383d082ab1e1458e8c67163102966078b13152e12e45d08c7f0026319a042c09d03be0dcc48d81550f0a2c6458e8a79162613040528c31008a03d404283d0814b29e404e891b02aa1e1c58e877f0f0a244c1b98a8303be042407f86210b361114052885b1601029658c81bd014a027c5a583e307d60f9c642841116322c4c09784c1037a0a34262827907a2076407a87a10f4a223c0b0895f190d104612084db05561b3a052cb19162604bc26081bd000a10441f083db07da0f9c29880a516322c4c21c828d0a322d9a052c0a50481321e025864a990b2c4c09784c1000a029614080a50d92311434183bf09c20cc2120ca3b164e134c19840a596260a8c14088470482029410280430e3d320e16f831c94f3246c0aa8a790f0d3206020831e82ab055464081df02aa2a5c10a879716322c745d08c66990329e42294c7f8da22aac2524a7992de16da0aac1df1626246c53c8155013a31f414a8283163222742374c7d9626130414581bd000a0a6c63d8037025e2c64271889d163a2c4c260828b000a0a6c63d804306762c242c088b5045131ee2d58205012a080a54bca1315ed0a2e07a80f307a103a61f08b4b07c5021658981bd0516021454b895901d21e1c107881e83c3068c0f08afe965b35a42b68d71165907960d281e515fd31e62228b1c81e3042407f80f501e2216c4ef4c778986129a635c62318d531d607580e098e716ac4234c71963a137c3884a1b94a632c452a81348eeb16ac11a46b594a6286a347cd731b0e28020efc1a103be2bfa1e0c4c3078117660798b6c8b5f17642fb42ff8a1e16bc57b89df13ca2c4c07a84c3025e0a0c10080370b55064e58c81bd0a561e3c2718a7d0f2e1e6410786f3032614ac249419395ee277c4f28b1301ea0b742618a270d6a17e434782d1088a0dbc1ec8c3d014216d44288be30b360bfc37783f10ce6064c357877498db07d42d9c0a107b1124e22e836f12a1027658b86c70d061384636809d15fd092e1df824b147502760d0889305422c7458b878f0f261dfc24d8b19038a27fc1078b19163a2c5c363809d163a083c0618c6316262bdc2ad8145103d027663884b90a3612b4368808f06ba1c84051809d10b227542cd84930cd216cc1df825118dd31c657b8c63162531be07881fc98db03fc084885a98d720bc3774371916a0dc2634c5f11281319e42184451875319625c845d0959318e0978c618982129a5e8ca0717a2282262fc0f501e627721fbc13902820fda62ec13302560fda46acb1710b2235262dcb1905062c640e1826a977b19443278b3d00960a540b0442988522ef262cc6211145315e58c882b0db9)))) (q (q (ReplayFast.packedGroup 6 0x29cc4144bfb96262c745dd84c1094a2fec58b8ca9037610ac59f8315066a052c6894bfb953e13045b08d1516392f0e26b8b1c97772c4c58c8c5b140611c4239884293a71f644d28bd1185623a442d4581934a274a166c9910b022bea094cb1902520b34421437b821e0d221bcce71166904a658c837906f6210c0944ba38a1e025c0ff4429847a08dc214490b9d5a1ecc4854b61936e30221fecd691ae21a641fe4ad99d5a3b020d6cd43035a35121a9cd69068e0a3444c8ac8869f301c1a9834e849706144ef42498496092451d45b38b66350a2a1c4450a851aae35586e08c6b03bc06d8634844b22cc07c82249507261456c487f9632070c5dd47c781f21e4c60647c581be03bc43f437f8f8a0dfa14fc29f06fd13a63e287c686cf13a41b342f989d20be23e7ca830f9d2d765418e98966b2a0c74b42e985d22cd212ec25d16690c0e6dc8302954f353c5534ac5958a14dc58b424184822c72519c1bb198926ee4898c1693572ffc58b48ad96c22c622c9c59316311df63be8b1890e32f0c589472b94661caa17fc1bb05fd116622c8c2c8fef1bcc5fd47a58c5e22b23cdc10316b90f961f6853306ae111404f82f107c91e360da8ba2899306f43cd4431899210c23c5c8b518b11dbe3fb8b1888b7116c4d546c58f1626ec362887085bb03d416e42e585420b92347cd030f4917be34787a485671dbc15944cf962e1e342f7884d099d242e7608ebd1215348e2cc866c85c70b8c1664aa993262aa2564cac90565348672d8e70957f20d4413853c80c708ac03182328e1f2afc3874d1f980e335a4f3c9e7063134666ce876c9a07340c347434f869e16aa68bc0f503f530ae07f8c2a86fb0d8c16342f786fa0bda628cb19050631424e9c5f1158626c433789d310b62f4450586bf112a17ca68ac36308560292689c29b0a1e2d1a688c3a50f612ff62f98bfd0be9343e3e88eab16a23b045b787b19e363c2c2d287b0991321846444d0d8ade1a623b7c76b0ada1dba685c363176934262cd87489a0f17b42974a23962e2b0c2f888590d8e288a116c22d07453416051866e832b06545534b559cde2d52681ccfb1b3910861ab842b084134062f9860f0ca133fe2cc867297132e245564b6197c62d825f0cbe103ed1b3654186cc99fb04dc08c874a99f71adc6bf4ced99da0aca094c12904e533e664f8d1d162632c452a84c499ef29d41064cf586422cfa679c03d063128065008b168b27213c2c94cf18a8a3c82677c3150096192a676cccd0edd25ee71c8b1d1c9e1ae44bd48378baa19ec41b8b9a99d7395c66f43fd8f4a15b46ce43f59d663ad41fa83fd164d33a61ab822307c5339e6db8302886310c46514ce581020efa599c0491665338e6a68aa698db0b146364ce1866a2b3a2d9c6af1a890dde1bb85b299bf39b45aa42bb8576216a1a7c34f180d33761a4856e99b7071c0e581f499b30dbc20c4305866a0c1266bc1fd16a607fa66ac56f1ae5334e175884299a322fc05885aa999f32c452a8300999b15bc3534ccb86ae33262098606998f15ac3b346cd8f9e164229fc6cd0a7d331629584649987390c72b4cbf8d4e0a32105ce6d16aa3a4a104c20904160f6265ec0370409035606780d502cd32ee43c8842944b28945aa4cb98a6a2a4265bc11b16ad32d601e816299672c741738335065d32be6a18d451092085c3b147a59ae61e92597c03d02c11e966be8b2f1b0e1e92656c50f074e07ea303c3e307be0b9c3034cab9b660bda654c04306760c62653cc9f196229543b5405d8b3e0172652c2eb0599291e4158a4699470a4c284402f805e00f42078314931f263c5aa4b3f863a2cfc18d446588ca25422a8c55105652d5e4c38b5692170d2c1d187b18fd22c1c48587b097871d5c35487188c273a5475383ef1d79165e30981f4831f165c0c745cf8bda173a3bec8510cae2f0c377477b8ef61df435c497b8ee61df2429c85b12f51c3e429870e8c6b126c31a4ca1913e18225d2c1c3036a2e9458b4c9d81d61c8a078c0f1132d326e2c286790ecd182e15f820d0b32182a64cc2a504fe09e264bc5f30ecd3256589875b0b0a17f2645cd2f191501fe058807e931f393c58e8e390d72263a649c9810c95322e1d08c8a992321441a04c8f912a284c5054c8d818a06fa613cb19036a292a4b3c905184d1aee35d868d0d06259c34e4c8b8ade27bc2624a259c9e2c747218e57144932264d4870e990f173431a4207840e1c8a642c0fd02061aac5274207840e0802640c88b00ed1d9629b852b0bad1d8e3b1876504190416073810498fb166c0fb4c319b2609446ca4c2b8be629d42cc8bfd974e19ca5cdc7670096257e12a895f0c9d2e1e59e8651169f16340b040a5814a108a53cc7610e790a0658c8281054609e20d2c1a5140d00be01e802f064a0c62309c3cf0c251eae3d5853e94a70dbc20c4a478baa238c53c81608cc70a541418724898b13145298b4e8b232ff42c88662927b13145298a468f6316443d8477d97fa1df212bc4c514a624f412b437d94a613141be47cf97fa1f3a2a3cbfd0a8d02e652980b885e72ff452984c5127a0bca3bdca53098a1dea3b5ca53098a1daa1a3ca53098a0d1a1d0ca530741154652984c50aa12b2652984c51591073e52984c5039d04d65298134821f294c087456f898a15ba180c4c514a60c023dbc4c50f6d) (q (ReplayFast.packedGroup 6 0x111421143f791ae259c41784df094604c41fb8615099a12b42618c9b12fe279e42782ff162d26be09c81f492ff11145248423087a2e624b3c43312ce02a427e847311921114212496799b22b8401d84df11ae128c2568139060e18bc40a8b17037614ac222808b03ea029c167833300aa05d40bb89aa8077015c01d4957888a10924a9c45d0959251e4848373083124be5458bdd150d24963928baf0e11241e4db86d891df367418148af81da0812128c7e7183a094243fca0b1772281a429c92b124a10ac677461f8b0e19e432642cd8c3e0b3241bce710f9d203e64f8cb1194e295435bc28d0d6e0d4a400c3530ed61adc14644d1911a23ba08dcb1715761b1c2688a5d0236057c0c147fb83821b5e53385b28d9b396c72b8c350d991aee615820c8a2f2c7472786b919d5133e3c78a8883072824341818304190e9e25d80f30a36121a1c9c8050fc90d9e28b800318610bee1b382fa82db14ac1e785028253200442d402f805e137c58e402f962605b4094802f08620e4c0dd849f08ba2e3c4de836f153e2c7426984db19b2150c222861908460e9c4c8888d073a1e6c55688370dae17cc33e8077099e07921d3c50f074d133e516853487272e3c4de84e116262c5c3638393158620a444b8431109a133c44e829d02361aec2cd8b3a87272c5c5c784e1162621642188b1d088a2c5c4de8a9f0f1e2aec1c98a90886311cc23884308e5706ec59246478eda33ec17b41298f7a04a22aac50d094910c658c884318b504a60b6812906de106458e4129805e2c4c094843109ae2c72218cb170d8e0d8c55685d5171226442708a2308622aec3438829014626bc2aa4431962e316c30c88590efe26dc55d88af11da10c22aac2a107c104a658b816d005e138458985550d8e2a7c4db8abb141204a44268af50d0e1e3c56b8add14ba14e40af8b1b0b0e046c40787fa82531b1c55d8b1d18b62c640e1828309c220a4150836f088a04a421180e71959173e07e8c2a8aab135c58e44fb9d7a0e8a1ceca27141e279215acb19055231420e9c0e701c105b658e8853162605b4323855509f600bc1b181d30c5e13ec4bf89a50b9e1654570897883a714ac2228ad313b202fc05d85b50b2e1e1409581d3094a140c4db8ae1154a0e7439586a5160627c405182b5034921ce4288d088aab2c6409785548e9727d43a54853963a2c4c0b682910c8e0dbc04b84450a1e1ef44ec8471017e228234dcac71cb51a362da859687b7028c1ed4647962e2c4c0b68945163204bc43f458d8a7a2ca451389e0884f2134379859b05390ee644e869a82f7191c483416d805e1a340b683b912fe188c57d8587155a1b5c0bd8b1310b61ef44de845d0942127c43980f5148e0a0c27a43b98d1a251458b41a590ce2b9c0fb416d805e1a344a389670376188c4bf888d09c22c4c58e84d309b61ef44de845d0942127c0b689bd0c461f6442889a518562ae4474885282db0dbc2958445153e143c1d38ca310a20694311897f111a2c4c2e98ba910de19dc497858d052a209c41a816d12a6255c0b0866f18be269c57941a5877202641cf808f125e23b40748b030b6a216c15080a3041e2f945808aed034a29cc5f043b999ae0ee41f38c06834b216c36181a4874f10b41d384271a3d274e1a58c16937715b43b68cf90d4d259e26b8b1c928f1a3458b8945953e2d823fdc7fb0ecd20062e98945125d041609581048f7b143c1ad84ea8d3f2d743e78d0e834b1a7c0d2820c8d1b2c4c58c8c5b072d10c662181e504190e4e58b86c709ee13f455d8a7d10521a741508946870b02041024377910a2bc2017c02f1626130468a8b1c851f214458b86870d8e046c55d85e716ad02c61c2839307bd00be0588b8f094226f43468b130982138458e84d309b62a7c27f84f718122c5c218802f085216d4050822f04621b240ec828f0c46274a147c42b06ed02c658984c1094a04cc2e18b1d016200542cb40b19626280c58e84c119521ef425281330d1a226c2e189810c460a3c27081f518ba02c457089a512f11ef626b8b1c8d1b2c4c58c839718b510d63638682872f030c06285b514050a3e58e8b13051e1a34238847309fa0e5c40088c30982185405284350f79200658c884318b50e5e1478b1309820e5c46185d51056188c4c0864b009610ac18a439796261a3423884731632210c62d42f985f20e5a1bbc4c1167e0c54191832106ed1ef657d804b08560c52346c28f162613045018b1911361e1441587de89eb2c643c2882b120d0a3e14784df16390a3e4008b1309c22eec5e18bfb137a1a3427e84f709ea13fc25084c1163a134c26d88c30862185422284290f7a0a541478b5303fa02644f3832119d11ef658984c119521ef4303806d040a0efc173831906ef0ddc01e85b490032c4c5dd8bc317f626f45cd84e10d1a130458e84d309b610c42148d15157213dc27f8a9f094213042708ae1005e259c2da8799014208bc11886c903b220044dd889d02261d225cdca9f0982302468a8b1c8d1b2a7c2608b170d0e1e3c55d8af5109a1b1c3468a091002057c42d88c3023633f444e880f0ff617345cd4c1787461ec2606c52b06ed2ffe58b856d1a3a098c12e8d691aea35fc6c58da11a720c0c5968aa7069232c408740b1839626dc54f8c0915c22c5c222852b014221441bb80b1054216ac11786c90c4a) (ReplayFast.packedGroup 6 0x75454f8333007626f407087e5162e1e342b941738a320592070c615105e0dcc484890d0832326c0b984e30afe1d9c33b885b01c22bf20b9c82f0c2a0dcc48483330832326c22284df10ae2b2c0e9403b8c2a0ccc417882303aa137c01d8c9b02e626dc2eb8915156a2abc3cc8175030215fc3b386770ad628a452441818c2a20bc27188d7110a209457e8b59112105d637681af09860c3208fc907162e082408f4173905e185401d8c9b03aa0ccc26f8373121e243443d844502e60a84178817514de1c9426181d282eb26dc417861519362a7c30284e30afe1d9c33b8a4910b62ecc5028a3707aa1c740c080a682e707541998907121e243443d8b17175e18540b9889f088a20bc01d8c9b09be0e1c58b82170476292442384c3095205d4638438784862e6a0e9c86d149105ce0de81b50aed038e2f98b3c8077185441781d506660244219803b128e0db41eb8387162e022c3c68bb90eca24540b9885d0db6074c08088770f3203d407183bf0af60c6c261858b149a1bb438a413989c62a1a08fc5ab040a027c09c40fb83aa2a7c1998a87037a2c5c22284df111a28c423d8afd12ce31c412180f5142e16ac09c809f1736227c07d811e86db0db46524173936e28c41c9847b06da05ca1c9ca310ab90e1e2198333070e18bc46b8814870f10741c9881506e60e1a1ebc333012200ec4e38b17036e178c1628ca4870f18c44674243866a0e1a0eac3d708e226f419986c503aa090c283882f1936137c222836f10da23f41eb847308e2090c45f870c91fb2c5c2958a9f015e2b2c09e813102821bbc05081d912ce01fa45fc909128922b62a387d08e1b0ccc2a1884310290f5e362824309be2bcc4178c9b088a0dbc4368a48848718c4311854283ab0ccc362882f1046137c30a8c9b0a0e11141b7886d11fa26f4233847110b629245148acb176604f4098885702821bbc0ec8bc710aa227c58b81d507ae14ac05086c9153e22fc1ea823b047e08341df86e104861c3450288ad0ecd23f6362844506de21b441786151936137c5798a48915b2acc4d9486d90da10ac2114823945e2aa2362c82308e211cc3624823812211141b78433084a329405d8aa48d8b11141b78b8e8c4f004c00b862684930cd419d82488c4f11cc5524393902a189c31583928abb329460f885c8137026c45f43458b560d1460345078386208a23ac30b162111363548a150c190fde15288fc8493093c124438785ce0cc21bbc9b906ed0c3630a8a9f105e1bac186887a85330a5414c433395c227fa186ca4d110a1aa437c8af7014e28843b341cd8d9220a20b9c0f510b903864938923093102be42d89e31902141a053c82f192d0246053847505c2038405389bd05c20fdc54f8af7039a11140488b170152137c0458141142e05cc484892f0eca06f45dc807300e2259c0578307094d02be43b8b1706622c4405782050b56047c4d540e181c227fa104c019173505ce1c38418823f05cc08f41cd95c227fa0bbc5310899024642783f70f1e029c4de82e109be1b6456b8add02ee185404889af186e04f45d44091905e1e3c57e86c5150214e40488a9482ef251c5404139920e24543b281bd117d03865168afc80cf16ac0338204814f137c573886307ee15743cb81bd061a22b44e3844505c22bf454f89b7142a284c50781cd115a0b841fb8afd142e26dc1868b0f153e15740de89c7088a137c045803b128e1d94053805501c203d44ee84c3095204e40bb82c5148d03860708208814f22b401d808b136e2a7c22284df014e12b20e6ca2d105e18545d785f31936227c3b3885b0b1616242bf8217173210ac2718a950b62264c4c580010bae130c29a89dd104a03d40e688430a95029e17084df09860c1c4ee833301ea029c42e4209888a015402b82c503ea291c66889e7014e2d6c1048173013e24d22aec4df15ce137c2ae8bd3095e2dea5e9c30d105e24925e1c1b718e92eee0fa85e318e92ee6045803b03e915761fb830d05c22a7c48a89b7151a243446b8afd13e6157430d49c78db2271c4e288d717c62052456c4df15ce22b2313c62710290e4e54f83928c3720bc30d48ad87ee2c5c3c7830d0db2271c4e288d7115929c64178bd2938328c435189c108f50c3626f8ae114e2128c256844502720b14211830c97231e3c5c84a21944226ca257c13d095d1c9630a8857095d186e30d8724975f07641548ba8958318bc4d28595158116a605185a8853307e414c4b0f920a2c3a5d4c82f0c2a13325cdc205077e015419941d5962e07540ba817707ad2e3e4648433084926be098855a84a704c461b4141828226ba127c253049e08125c4c5b5095d2d8679c8666826f16143b3813714fd224644885390ba62cf24a0c6a9142a27822afc55f12812d5e35485f2812315fc3b340678122019a5a9c0b50b550aee5078a110575148e291844c967f049463042438542090a411c1bd0376208c3964b3b8d22338c36949e78046279a57dc40915e12bce51a84ac95cf04c42514aa589be29c44d784a2948f169c5234a5d92ce1822523c60913cf02d4303496780aa0cec58843f792ce0fdc4f382e108ba28b457e49e792ce0fdc311882f09be235c25184ad026213342618623105e21b464d89e7149128b6311882f10da25fe64d885a87ef259c41782e107ee117427e861515fa326c42d8b99087a))) (q (ReplayFast.packedGroup 6 0x105c4b58975025a0bf412e800b0182327c6588a55017221246bb87b9033e35a43238415137a031406186d10b6a11a45d285fb0a0e3a2c2d28f1b1ec63c2c727809915462fcc54c83af05c202a44a08843155608540388c0b011207f414a828304c2346c6d5893d19ce0ff41bf8cab158e396c3e48a2b0a8e035c5ca8b0d080a273c2f98a3d0eba1e6a202c1d5161a053c2b58a8481af035c79c8a551962327c1418d1b050e1b4c71c8e410a2e3a4c20284a709660c1c19883ef07aa25ec1a98d2f07862e7411144c9950e1c5c2d78a0f13ca278c0cc856480ff166c48380db0fca2a1c5478b170a6e2ae426482cb03a601fc4cb80af041a216c5d98a2f14521af4370856b047e14bc33680a314d5132606d80dd0bb6177c2fc879d05a217fc264471790821c5a1cac2e1072a345c4ee479b91e61cf2202c2831a362c7426f8b851a5e10141a98eb512f60f52283ce8b018a030c36884690b4a26f45d28f1b0b6a3d8c7858e4f163a1b4c0608a551962327c04c8a31145e28a479c8e390d7213a43e685470b5e2a8c5f983af0152210c55580711596302c0fe84df09b6134c141826101ae34bc68d8dab16ca0d4c0d78ce7080a390c512897b158e3ad461a85068b5f1f945438a8f029e2ae42b5852f02b20b2c2d782d08bf717342e98b73153e175c5878b170a6e2ad4557807f015e216c5188a2f14522bf44d988850a5e22e416885fb117901fe0018a751936076428f80a300fd067e58e897512ca25bc31985cb0ba2067c3cd89bd018220ec06180c512ea25944b786330222193436885b50cf21ab458f8aa1145e28a42b58a8e8f3726f4060883b0186031436886ad154226bc0cc89df152e1e6c42d89970be616142cc89ec833f20ec0618417081e279c41d80010332067c42185c3028a215c25284b90d5a271c4f049e791f2288445a8111159a12b425289e71555288620f81f693db049c2dc49e785aa25cc41949c7972612024d7c9bd0b6a1e1c543494985be15c2483c67702b219c213bc295105e09da0b4c5f3120d02364a489a1011900e601c816880d71b0c03589cf141107ee04781b903f5264e5b28c2693170a5461341f981e6146c0fc86ce8e5714a439544498892108a4b6c6a9149d241e49989370ce1048e48381228c570a0c1458b468bff166c31585fe92ab1e145508a8c81930b6c56780c90769251616a83ae926b1304584492b8b12210432649278a1e0d8c1d745879056193432785870ba2216a492c09507da0eca2dfc1bd0f1e1e142df8b1692472c4c41786e50b81242e58986e51781241e3568aa110d11dd63ba8b1691fb2b844898b9117b6297a302ca9f0c0920f625c845d107923961a68b16899f2aec26748cf95c227fa44cc6ad1542278a448c2a10e21222e25c8c82857b2c7422282bc90f70efc124886d812a335a206c6a30819218e551850f151921760da828305350f3e00b8011079e14ac1ec485789861292398c1df0e61214e58c861518ad212667186d30329208e09786f516311e365fb84a48e4b34bc5898d1b0da63372390c88315e11c762708c648e1b26144e146ff887a261418e46ed8efe2aec20543f38f2e0fca347c68f07f91bae1808caa8db71e1457745a181320eba1aac16f132d0d4614a882f011e143401b4049809216821a7c23904760d3c1a88355040901a604a806919ad0a16260801900360a1236cc3e905ce27b2362c6ad15f101861f6806107651a7e550891315c5192658c889d0cb901ae36183b880cf0a442d5806701da168a030c06b00c20f7a1d8cb05076101a60378b0500d1191e6b881c51b1a25b2034c06f00d20ec2180c6b505fa34e46718d7306021a3c0d7460595c2242454345e59e161a7a25ac4b5094d135626a84a681372c5c2f185ab0135162e4aa89b28aef0d1c323455d9afe2b22283ce9507a910763688bba87af17942e243d5966a1f544854393801a0da40478720870f212458986d2869b1e3c47243438f1e2a12199c1bd0f0a335a186cab918650bde55d85e70fa5094e6b48b171afe15b465f41af8d6a0bf469c8ce3069215bc1fe8d69068e0bdc44c876c82eb130431640fb932216243244091953e05d201dc03b09be26bc22280fb068606f41998253137a1b6458b84df175e024429b82088123024419980fb0bad024612981af061a024401d8615105e2e344294343866603ec129803b171a0d0c37686eb152a24521a1c333105e137c17f8924861b00ec26f89af01f60c340de833304a626f436c8b17035e20bc30a84df187211145d7892b0bae14dc104430d8666094c30a803b10ae137c5c684a685ff04f425342538076218a104c89f048629720eac595189106be19980fb035e26f436c8b170076022c22f8141171a137c25341af81f60ccc4e38b1701220db40458aa4830321444554175900a2a1a08fc34d068503ee01d80fb0f1e0bfc58b40fb80760ccc1298a71109e0bfc58b40e18c46215a01dc03b137a0ccc417882303aa2a7c26f80e1150e2a3c3f281bd0f322c5c29b8175035e2ebc44f80fb05ce259c30440fb83aa2a7c199803b137a03843f28a87037a2c5c4178823151e1e640ba81af175e227c222809109be03ec08f8005066a06020e9c88b152d06be5578ab50c2a20bc376830d14521bfc66341818302162c215831a830318544178767014e15ac514844c82eb) (q (ReplayFast.packedGroup 6 0x2ce435c8e950f921fcc75687cf1d861f741a582350f6106660cc819b15ee296457f428982220a2424c8278822b15cc060896500da18cc59e86790cee210c0618aab059e216c20b807f037a26dc1ca8101055225ac20a840f163a2a9426f80711596292444c83b7037a2f2408a43b787be2bfc1508891014e015423282e103be0edc2f982190c0511964a085f3000a31ca1efc85b136e1efc3e087c30cd22c6c502859f09c222421cac633082e01b42b980c1018a030c03f81bf12ca2cf44ba896f162e2f244db8a8f15262a6412cc6770cf21b1c58d8a3d147e26ca0ebc4a30d8e2faa0dfc1bd1556259459e86770cf216d45398503094613842958b170d8e2c6a03fc5731086030c555896500da18cc0608b3d018a105c03f85b503ae12942818ac50a4e12e425184e110ae19dc33c8b1b136e216c3648a0b0e4603d44f081a10be61af203fc07f12de25d44978bdb15762a1203fc573018a06fc4b7897501862aac58e892f1c9e04b417e825d0182327c6588a5501720e544248d770da634bc1d0856f1ae63634350800b0f7218cc0c08dab19ce0dfc79c806d082e25942078b171afe17bc6558ac71cb61f2451587cf08ca25bc4ba892f09622c5c29b857305560a8c12c8975018218cc1ca81811b5604b417e825d193e32c452a80b9109235dc3698d2f074215bc6b98d8d0d42339c6bf85ef19562b1c00587b906fe393c72d87c914561f3c06281bf163a3d8c4b2806d167a3ce420b896f082a103c03f85c511ce028c1ec83df05e22ad474f8aa1153e08441298e8b043a28941f78b3504461f44755872f096e033a03fcb1d0ae6210c10a80c315563ce42ca8e39156e390428b8a9f16ba3a2c7498ead0fba01fc1e044b197b62a12232c27918a20a5468d864b05661624512897b16ba3a5475687dd17b62a1423284690da224541e044659e72128c16584d7153e0f02214ceab0781101625c8c7e80ff11a403f43c19ec62ae406743958ae603144ba896f082a24bc5ed8a85037e2aec58b82a902290b3e61b8b1c852f26dc5cb40cf9e16033a12fc2fd1676212468d8d391a5e137c59f407980f22e0a11ac3a307de3af2103c25904ca081a113cc050be5084654c8c4a83fb1aa412d419f8dee1be4325406d92ea01b458c86e5105e11ba0c1cc8b0e49056605488c8829f336c2f188e482870efc0534115962e14dc58e84df0411035e05f85b4819f3a7c3fe829713a5029e58e832f16820cc2044cb1d09ae12b4198830680ff030c26b8aab094501b6044819f163a030c060809912ea105c4b78415081e18cc03680d700fe060c06085cd12de25d403680d701122c7406180c5082e103c31980a708ca0b2c56288b511661024548849b14662c5a053c5d30b9a25bc4ba80d7013225ac4db81d3132e235c053859b116a045408883f103b2214442c8c0f162e29fc14a851f04f2028c55580cf162e0fc40ec84c315e60f0428484db09a6196c3a7820d0d92000c11a8775059e10a2067c0af0e32000c52881fd0b5501fe03f851b075e033c4a88143029e24ba03fc9b712de25d406b809912d625940ac89b712de25d406b809912d6166c08a807f120e249c2878c0f07620b8416a8af71556216c42b85c1052a0e520acc1590132215c5178a29155616bc16a892682b31c5c1088a13141e28542f985af0a5e249c28781590766216c4cb83950b0a16642dc8295024d084604c8af713c60b840cc83af0aca21120fec2cf05c5029e0e98997014e130c42b83c10f1a2aac3058001173e07dc361874e814f074c4cb80af089a29d464d8585014e076414a834104f22ac455587190002154a0c1c0c10b9a25bc4ba819f00da035c4b58417082a18cc0a189b700fe17ea0a1c089163a030c0628417081e0b2c2ca82151742210a06bc1bd038624ba036c9b7081e02645518417153e0ebc044806d14b629a458e80c312d618cc16a8aab17de159c3de8b17044e2164363815914ea060a067c4170186031420782d90596210c555821501d632742ca81fd0422158a036ca9f081e02645518417075e0ecc0cf896f12ea2e940448b1d018601b416c884315561e442ad84b104fe0a1c26d822280db103c04c8aa3082e0ebc17080890c6625ac06080c3163a067c4b78975174a0ecc05a812d1ec6035c0a1806d04be0a1c13f8b1d0946129406784db04450b2e25c84ad18fe0b5c4b9865880db02d41708aa30132302c568806d01ea081400182cb050a0b54555885713c2120442d863d02b214ba165ca3105722c344a085f282872a8c04c82950a3e302c568806d02b2050c07a82050596000c2ee885b0eee278442b8a311556000445c40d781320ebc7458c9f05fa32c452a80b9109209746bb8d690c8e393c58e800b0f721b4c45a81151e72235c71c8d2f0d72303c4a482d509d21f3468d87251e162aac2a381af07fa16942518bef1c820c0c26b8c110a2e290478d8b171afe3a4c61a856d0aa225ec1f783d48113067c06080c3018a02644ba896b082e25944b78415081e18cc4de8089022a044436885b5174a01fc5518a9f15262a641d780a9108601c460582950506193453f867d0cf61d742768535188102264de80c1193e04b417e8cb114aa02e4424825d1aee067c6b4864700161ee406180c512ea25ac20b896512de105420786330da216d45d285fb0a0e1324319840f12de) (ReplayFast.packedGroup 6 0x14ba167cb1d08e611c446484fd088a276206ec1f70b3622c2035c0dd00d50b2e42e862a85930ba46a1825d04c6347468d8b691a890b062158998854b0d7c48f42899626132c51c427f80960b22104c2091639026e00a809a835f15dc0d74137826e2c4a12fc4670e55073e0e7830084b3073c37542538c362c62128c0ef15f5065612f8194848720bc4c5424183960e4a11ac9b90e41089e1218b1c844b18540c0422197522c62103c9671639077651f870e837f1bc41f9419f88c22f0a0cdc7eb04a1053e06f8224812b02541d8412b803a00641c341158046007c1c34113962e178c3ba4111808a205a06cc2db07d20ed2065c91d0af901fe3278295170d017e5518aa1012e2baa026cae10fee0132028c41301d1013e2208cb8809b114c6244033866200cc3884029802e2c4c4ba8417081e18cc027804d0a3603cc26382df090e017450185c3094a2c640148c13162e26dc58e805f002e2c4c4ba896f081e0004459814f03ea032c0288cd680bf017c45a881d00fe052c0fd81f48193138c06c404d9e16005c58989750c663ce402e8a0309822c64252889b009a2c6445a88b309c6195a026cb1d002e3474131825d0d6a06546bb804f1ad2191c6d48ce712ea01343198c131afe2c5c59689bb158e38e47208c3500161ee41bf8e5d0f921f3c0148b191626130420b896f082a103c35c828509ae3c6c4db807f029e33e4129869719be169458b8da91ec62c4c67c846f04a60a544bd829b1d2a032458785d70a6e3322064ce8b01920f541ff820481b33d8c4db8915061a3a7c1f78eab0fa2033a044c85b041a225457f405f8c66146c079899d097623ac58c889b0052304c09584e3162e198c0fd881e809f005c58980891405013600b87bd162e013458989750c66017c0274089963225d4319818b0ef901fe16a8cf5106501b62e383d680bf005c5898c25163901762518b630959013e58c8493098212b42528be909c229cc54e404d802e2c4c5014049936e2a84435401780fe0b542b980c3018a012403f80170b6a165c58e404980fe15cc20b8415009211a458e89a305da0222024c573025a0bf412e80c1193e32c452a80b9033621246bb86d31a5e0e842b78d731b1a1a8400587b9022a3d8c03f8001018a3ce4036897512d625944b78415081e18cc024863516fe1b1c42c88f91b56339c1bf819f022622d40888b1d1c9e12ac3a98e390c963a7c38586b9148220ec1758d1b0f96396c1f78353035e1c441988a2b12f62894019805d0f9e3a545ae861300be1f44756804f0ffa01341d18be71a2101262b980c1162e045403f896500da18cc59e8975082e25bc20a840f0092099415182ab0946129c2ad80a9046a0ed41f383eb0b9101264b28b3d05aa19e433b885b136e25d44b78049161e2ae45478aff15460a8444a8c4f163a089c198404992ea2c5c4b781bf12ea25bc0b989b7174a2c5c33f80d907d20fb458b827f046e0b04423804900fa104c018832a81b30fac1f3820701b212cc25680ab048106fe33580e9046a02ac25c84ac82e70a1c0b9419b822a01fc0008573018225940368633167a25d420b896f082a103c09e88dd05fe156c4de80a9076e08d45d283b5096612f40cd828903ba06fc58b825914b214dc0c08b9d07ce0fac1104259974a2a14271827904fe081a110cb6504f1081e1e88222837f2aec3e3868a833f126c26c419b854a0abc1114115822a137c58e41158ae604b417e825d0016030464f8cb114aa02e44248d770f721b4c03f806d0c6610542078d2f074215bc6b98d8d0d4225944ba83b7167a3ce44b789b7174a045422f8b1d05b20db208ac1dd15420ff4181837f163a25bc4ba8965167a08d474583b703ba2a8455186790cee216c4db84e112d6135c26984db05aa0db405584a1093e2d7c24c864b1b560a541108cab04f22b1c0ec8115167a19e433b885b136e0edc518819b14620a544db8005057203d4351819f0e0a08040ea874d0ac6167c1a2832e833717cc4cb86bd12822c6c460873d0ad5045671c831d0d72390419287cb186a145c2a38b35059d01fe2b980c5018601fc08a8aa3018225940368633167a25d44b783b70a1e07720ccc82f1215045623e8c7e80ff15cc0618aab00fe11a425184d7163901fe3198573018a030c0608c9f12ca01b452a884300fe105c0de81bf072a045469786d3025a0bf465880b9109209740058d770f720e842b78d731b1a1a8458e8aab1e7225d44b5896f082a103c0cc846118fe0b2c241844b090a16241038c2104f1066606083b7167a19e433b885b136e1b4c64f8cb114aa34bc1d0856f1ec606640cd81d904ce36ac673837f046a077452c8bc515262bfc12c8e8b1c9e3d8c33b8d7f0bde32ac5638e5b0f9228ac3e78b3504a6289474982cf1d5a167c3ee8669019e054444a83c08337327c52a83a10ade06f4144849b09c61e1c6d583fd19ce0dfc0cd43c191f2265c1f841dd8cf219dc42d89b70cfa2a3c57b8ab5155e15ac2768a3d14521cf452781dd16ad0ede5178a990e2d08d64db86770cf22a7c0578a2f136e19dc33c8a9f0bae08d405742cf9d163a4c75687dd1ec6033c1e08aff0652225435e85f2846b28a42b5419b9afe3c2c7278b1d193e29541d0856f037a15b414484e30f0e36ac13c8c511ad2094c65582951a36390c5128ac70c961dec61a8e5d16ba))))) (q (q (q (ReplayFast.packedGroup 6 0x7742708a3d079a27a41e243cd976e13842ef863104ce09b40ee8b1d10a229d44de826f140a2854509885b0bea26c42cf8b1702ee11142538b110e2202ac4218073108e178a1e2cabb158a121458e88510c6226f41fe826f088a129c26180790146223c297859f042215ac588871113ca20d456b8aa9079a0f14170830986120ed203cc06d04ce01e22fdc2110ad620d456b89948bc712f41a745df88d207722eec083188a211a2edc7dd019d012643a80488ba70864102841305ce03a41e086bf162d15ee5518097075d14d629a8b2915262a422a9c4df167d08ae58b852b1a0a08aa293c9b110b621fa28bc28b19910c1620982db060901e643c80788a271b1c58b815d0cd2216c31f8ac515fd141e3618a750c7e2b1457f8a1310b617d42f08c7c89db178429744e58a4e2c8a0eec1dd16390f7607a89db17b6278212aca150d7a144a03bc9b711120ae403b80f5181500a6060802883bb09bc2528c0f03ba38e41878b1313fe18e400b8843042a01320eec26f04aa128c27084d7181e2c4c1ee8d7f162e34bc164800b0da6346c1318d3919c635dc3dc86b903ba303c58987a513fd07766b4864709d215b4596830314821f2c4ff88cf025a1c94353876d1c8230d43e7826f0946135c6078b130d723ce403683fd0c62005c2db822509c6246c20689791c9e0772206c017166d0f763638abb10510c4e42d82bb1a45095646b8b1c83d32b142958a8c83cb211c11d8b1683c321bc52441dd8ada26dc74f8f0b1d160fbc0b4c7d10f7a3d8c59a8eab1d82033c1a58cdf0f62395c5b78e411d921db457089630d4e1e846b44129809219dc276406d80da154c46b8b1c810f22540f281e1056d01b6043826f0aa6128c270880d102220243ff8ad715ba280c2e0885700da135c58e40878aa615ec3188a0316260304043855304de128c26b8b1c810f26dc55c885111561e5c043849514ca014c28b406d962615ec31889b7157210340b48c8f0af6154c137826d0c6208345fe806d0b3607dc0008897108620a4364872909ca1c8a043cd2f0592154c3188a0316261b4c68d82631a72338c6bb8507038a35fc64f86b50e4a17bc1818b1700161ee41bf885111561e142b68d690d4e1db45638ab907fa26dc2bd89230dbe062c13784a510ae128c2708f391e1609b41308b1d1c9e1ae472d87cb1ce21f3c6588a55191215445128b5d0faa021c55c89b7162620bc49183dd061e0c4c2c480f514fe1d643ae81e90a9e014c09485f304aa249a043c97b1d2a3ab4760834b010e3b240ee89a514d223a4029820c810f3a547568ec116de1ec43de8f628107020c043816689db20ac27645cd853613041428ce104090f761ee8b128a0f174c4db85cd0aa62af43c7857b04de18c458e884f0be217cc29b8bd51352075c3638abf0fa6173c5f7820d10521f8444b85070a7a2b5c2d645d38aa609bc2e88b1c8b9b173458e45d189ae128a2e6ca13136e154c55e826f03ad16be22789a51a15165e58985890e2515f628c8b668af72c742a9826f136e128c26b84a309c21f622bbc4a30d7a2faa0ccc199162511f60fb859508f9095604c82548adf2c74727810d0f99156e58e8e4f021a34822a9c55315c22c744ff4169957212542cd88f117fa05a429c81e103ca1cc22a9c4690c62031406185b5137a07744ff8b1c83bb21442e78ab9061a269448981dd11d22e5c42d8aff112e2254271820d0b361f644788a3d042114de33e89a10cdd141e44a820d0be6141c036451f89be2b2a28ec8510b9d145e2cd8bfc82d322540b445098ed615b43b64507926e24cc337416b866a0cec5a3407980f2210a03ec07d02d511862228cca8287050c58e4395872a2c2a22fc41307610ff61fe845f08c2210a276c5d104a90fee28583fa89cb03d412d448784da18c413087f90f0a07245df80990dfe192a18ec48717790c6618e843d0631132e1ca895e86330c64025857b0c99121e2228a82889710dc60343fd84de2dd21eec5890e290b4e16982e285d315fc025816084d3142c16f8a17090d078e270805c836f01744a184a281c304f40708b18834f1304145416585c20b7c42d89b713bd035621581bb036e06e458c8ae1037a19743728b13098218bc36e82950d4a30fc22986f51136229c25383fd150e2b141868aa302ca2454225835705d207d40008945015602a4324809903c609a427285c501aa059c05181a707b90ba6589803d05d21b2c38f44c99626130436880f3165d0b5e16b8ca487f7149c1fd411182222c4a262c74702be1a72094c991111a241454f812913c912de09e8c36896310ac1b989090846111458e41018202211a07dc8e3107617545d580fa895712e44a944a1936e1e82249cb130b1226b2242ca3f0a39120e2cc875b07e111f6590823481232434048446d94621b12235cabb151911964b6820c88970d5c49243fd837a0ff2223cab9172e2f14542444187de3af21ffc35713b10ff627f8a84865706f43c2832a87e7182462289aa87bf09b413081fe82df1d9c0b78bf487af14cc63643d5967e00ec58943d188d6128a1e0c0e907c22c5c051884f08d90e8e61f8452872b194c025439388a6217a1afc4470a490cae1488958864b14ac303430193021734071414f854227140a741838d6a060a176c93d098a2c4a174cb13007a02020e0c56d03822c5a16cc617134a) (q (ReplayFast.packedGroup 6 0x6da0edc09703fe2e8c62341bf936e0c320d1caa1136e07a20d0cac506e613e43934143963a008401181428333008c00e8304832f17cc29d4185837a1e3c13c415d89c2318a08fc13308ad044e0d9875f162504263ad85b881b7362c6d0407990962184594406f9c720c2a026c85905e900e6137803908d2174458e40398226214406080c3018a01e4150806d07fa09bc3188485023e00e4261815d0342076c58e84a5094e16d427084df032e042406d80790c6209bc03682a10182044c08f803902ba068c7328e4f193e1ad417e825d001632c452a80b9109235dc3dc89b709862c7425384e1086a071426f81831afe17bc181837f0f9a099c13681db17d61b244238b171a5e065c26984db018a030c25285b518f2001479c835701d201bc026840c821322740fb859b0e9a07ac08482110cd904264db84350212065c0fb85ff05a217e449085f70d1215040858185152e2a24546840b13be2b5c15282dd059a0a220aec4c310a229d40ae86770be61af458d84e1094d05764288a750a5e19b42cf859b163a111438884e1032e07dc0ae85e10789065e4db81bf0d86272c5044039823e0ff44db8113018218c44288a750186031403c82a100da09bc136826704c200e42cd8b1d09c611140cb81db13ea285442d82e50be6057426286b30a5e0ee40fb89210146273c10a8843058a32ec1e781e91512102c3ff8423054a10f443741978182327c35a82fd04ba32c452a80b9109235dc03c82a104c218c4133826d04de0ff403680c50186044c08f80390b3e2c742228c71030635cc3108d2f0e22134c26d84e11c9e166c24289b71e72002c3dc885114ea0ca436486c70d861af43948847162e35fc0fb85ef06060dfc0ae80050342068c22189e51656278439e87cd154603d41088b31081a08ac026415d841a17cc2764039890a26dc4288a75054219b40ae885b0072138451e8b1d042211144f281a1041a086424e80a3136e128c2da854f00660dcc20983e0807329d40ae885b0cda26dc1508b1b0d921b1c35e8847162e17d40d081a318f227944f0821101ea1cf43ae823906ae00e208fcb1d15762c5c03c89f713e227ec562848507fa26dc089863110a229d4150806d04de09b41338261088a092c2cf859b065e138c16180a3013e14bc33b835717e2047c56289f1157626dc261819704320efa0cbc5f3032e295c1088225144e0fcc1458b12823f0cfc0d0820d0432174c0cc811f034e29e42fd433f90a2279459589e11546295c07a822504020cfc01c42c380da2862125c079158a18c442882a100da223c50c4197962e0a840d08a9713be177407a8038830b214453a879709c6014c2cd863b02ba0f12089c079163a224c318826704da0ff403680c5018600044218185032e06744df80df01de0a84137811308d21742089cb1d088a121442883cd10222b5c12582171362057433b859f0a5e0cbc0518cb306760efc08980f7162d092e58e8a7510b6083435e824b163a11fc2cf85070ad6084454485b50aed092e336859f0e220ca41618a5704950f3658e844510a229d41e685130cee17cc42d82190a4e136455d85b503ad149e58b885f1432027c447859f065e0efa289c52f0cda028c39d873514322b1442f84c516350f3658e8445090a21444108835104e0f342cf871118e2138408d885f0a2619f42f985350ec20b0a289c52f014628621e6c66d0bea19f435e83cd0a69141e35e83cc88ff1af458e871106520b0c3b0856a879b28f43b08754830b065c4df800110a229d4150880b0f1e2c5c0c2878f10a216ec447859f057906164498b1d088a06142cf866d0bea086423f803300a1061658e8445162e29d4197871118e20f3429780a3030a085c659833b077e03dc089447f89be0f320c2c4e110b6061410643cd89c219dc2f9885b030b0b0c4c3818514b2277a1e2c6bd163500e607483ed08262fb41978b3300710ec61b9835b0e4d0e4e2da87bc80a30d5c028431d86b6143c1d8421d8b6a235a0eec4690ba105e6222841701d1050e2228142821b35a42b6855080f303040ee807908e611c442140798c62099c13681dd1c9e2c74658810f05fa09740058c9f14aa02e44248d770f72214453a8f390b4a26f41308f630bbe0f3412a8527162e35fc0e2810d1962043c17e8c9f14aa02e4424825d1aee18c40ee89bd10a229d42ef83cd0a4e07146bf8b1704aa099c1368e4f163a002c3dc8f39158a01e42a680a3013e223c29785ff0cee17cc42d80050886281c36486c30e82211c69781830bde0c0c1bf87cd009a103458e821d09a60f12086ca0b1052284c42d86c90d86144c3a087290e6a17cc10b855902f2211c2cd8d2f030635142978d950bde18fc283847f0606000475a837f047204342b7831d0f0a2a8420589fe863b35a4353876d158e396c2ad831d15c2114c57683930a9e1fe44e489cf0856173438d431d8f9e3c6c7278b1d193e01b474f83fd1e1609bc3188ec9108617942c88071144a395c2a88e411a3638e4260831c8bb7177465e440d888a0d5c21f8423085a301a026c10f05fa295405c88490bde0e1c7b18b1d00da3a7c1fe8ae108a61e846b482390ada16ac353876d158e156c3e7840d1c9e295466f8a251cae15447208d1d1c72005c026440d8bb6103c57086310c0a2604206879912f22c4c2ca82848bb72d7475585da879b) (ReplayFast.packedGroup 6 0x3a7c13386310b3e393c4c7807116ba3aac3ee80310d921ca4423825b049203d4197872319a500c60258cb3136e120c26187510e0e01cc5628077153e296c01840778b060b841b68843149e085c215831b06760efc07b89aa80e726dc25e8b1b08a2085c183834f077e0db442380f7108501c62b689b71d3e3c2c29687671d160fbc2a3816880d708ac3a48673046e18fc1fa852b0fa23d8c71c8e41186a169478d8f0b1d3e393c4c786cd16ba3b247558961026e033a02dc2dd136e214402486e50082120c012826f17de0304130803904ce18c43638abb030a2dfc5d684ef1636075c0f98ad70cc20bdc0b8853d03ce2cf2027c2bf089e2a0c2c486d5093217cc04c8076809300945898a0280632d74214402b805600c438f4041804a235a01ac413012a0812016cc9f14aa1422012c9ff004a2c5c016826f04da0984133803500821e9411c884700f62d22020c49f0bb900d60208049009e00d45708224809f069c589404980da00d45708041004a00b416e803904da0984133804f089e138458984c10091013e318818080932b842098049158a06840564049962e104c030806b0a2e182402d837319c20cd416d892f070633cc1018c0a806b010401a8025162e00e4227806d04de09b413082670f0a138c1078049162613042ee8071009e2b1414582e50a2e1824030805b19c207d41c18381039101c62ee8b13162e13dc27e8516809f01b401c826f05ba010401684e100922c4c260802504ce098413685dd009e00d4271820f162e26f4227828b08260184056805b06e607d42a7807300e22a8c0f2816705d2121c16d85da815b2c5c30380e916960a8417381cd0ee9018617580ad01d1013e5898045022202f405484330629012601a84e3005a138416e84df0182202c40182bf137a1fe457080390afe269c2cd82290e9a25743ae83b70a5a065c2b5821100a5010601683fd009200e4227826d04c203040204049818227fc4c2802d07fa2b844de849f006a09bc13080390c62267c4d3806115421e143868049105604a44168a270b5a19ec48e804e80c327fc09682fd04ba002c01683fd15c226f426f8d2f1a7221246bb87b9004a07145ff837f1afe2c5c5968d690072393c52a8c9f1a3a3ce401a82dd089e01b406180c512d2105c4b5840f137616d465887f7158e138c09c82c31cb6181442f8aa314563a2c03087cf166a1b640648387021a2892094c9c30252161c5e68aa11056277c32680f5169d01062708a310b12137c54188510dca1b5424c82bf0be6026403b403581de03e44de83fd033a27fc48d803511061654518887d1282030401c844f150620bc2c48196806b00940008039089e01b4136826104ce05e403683ef1c7200b426f8d2f0592002c09681951aee1ee401281c509d2067436986e5093e3ce40008d7f162e26f416e83fd0c620cec0d38b091a361c940208035009617bc64f8cc1060620bc53f875703c22a7c0e9816e83c317bc26f8d2f03c232c428441e19d3e38e452082c31d16151c3e881e11ec611cc421417982f2210c58b80730472211a0bcc91b15c22c5c209806b09420d5c0bc416f930205ba0f0ce9f1d1638e47208c35166a3aac4c780ce833b00b424f8025162e00e4227806d04de09b413082671626177446789ff123606740008039089e09bc130806d15da0a844218071006e01420cec28b082601ac250835702f3104c66480e900b20b9c5518b4680d713f41924059937a2b1427b854e804b009442780c1018a030c16e8abb04c209bc1338185005a13844de8039089e01b431884df093e16d41ab86c7086a108c4148a09087a0a8450a83c10be6016413089bd04da00040ce8843099e01c41c88c0a80b301642f585630fa619cc2cc838f07221f5c11f83de80b32aec21a86c7141228542f98427109e22745fc81f7196e03d435182f7162605c45de402585ba2aec130826f04ce061401684e1137a2b840358039089e13dc16e8abb15c209841378267030a01b41d8802d09c21b1c41482a1187a01644de8631093e16d4012802708a22dfc672406b860a0d3448e891b09be01ac213868a805b030c01640ab904e20d4594402d805a05e40558842805b07844de826f04c2099c17a8473060a01cc0bc82e7007209bc1368267162e211c0bb84a7096612f460383450b5608dc11e844f086e0f9c0168a9a860b061423542f580e207840bc82e704da09845518aa1040200e422782670c620bd426084b3097a2c4c5bf8b1702ee16ac11b834f180e088c21b8455005b00b458842f584de129a122c91d0b59080e03881f483c32b844ff417984c209bc1338179030a078427b8ac5137a00e44ff8ae112d22a120bcc9ff03c201b458b8b4b09ee2b144de8039089e09b4130826715c225540bc83e9003600cc028401b962e006c11c82030ee9078606281e10072113c036826f04da0984133835707c626f42da84a707d20f9c227852513fe12cc25e896900660d342508413162e091411c820285cb2c5c1f48413135616ac101c07b04020e6c101418793222234437861f030e08320f0cae113fd04de26184c1162604dc0f042dd88d209bc26b84a285a3042c0818762859b2c4c2bf8a7e858b0dac41842c38f92393c72d42a58d6a0d2214eca0119550a264808b36849734e4671422b89160a7420841eb937a119c57f41e989c2))) (q (ReplayFast.packedGroup 6 0x13ea25acf0b0969131e0ec8276869b26dc1a643c5962e15b46bf8d69193e0f1414644c5901e1b5c14644379ad234bc68c86d7035d109e0e0828c87d310dc1f4842713de0bb2135cb19050609aa1f4c3e9086d04e61b28138886f35f46c38b1718a61fec18243b985d20ee20bfc33b02fd101e22b82f881a712cc26a407581a601d2200c5e7086d043e2008407164d02e60878a1f017112fe22b82f889333c3c24c44b58fd2027423f8f3105f2199c22b438d9d7a0e32258c5450fd9127e58387ec89332c1c79144939d561f6a005c00b0f71121e3db87b888ff3d8c349446b9ec61eba22bcf630f55115604c85c4856314c415840cb8c3a032a072cc6b16310076011801c8137039458c400d801a026a0a1c14316390cbe1978b1883cb079458c423184622c5a090c12116310bb617a82ec826f12fc09b409181be0242221c3c111510fd61fa8b1c85eb0bac17a40b98172338a220c5470fa90f8e26383e2885b269460c412382461e0a1afc44106be10b458e435f86be1e92216c02508590d7e589855316390ac6158835e85ef1f5c17b444189ea27fc58e443d8ed21dc421e43ed888a30ea173c09f07da2c0a0a1c2e7028510f660e8386886f1a04337442d888a152a214c42f1192255a213cd0d07d106060c08e928823238420843f39afe0fcc58b440f8fae103a13ec2a900da09f2211c78515c21a7a208c8df08560b7c2d0864a881f1954106432599be0c921fac69b07e909c6720827087e733541f940e195c2038208cccd51a19045e08c811687ab137c1ea4271861a09c208bc1170ca510364db8954877714fc79c83ba87fb2b142d38608873726dc1cd407d81da01f21fdcb171afe15b467643f586f21ae21f9cd8707d315b462941e183c22d0a1f1c2df063d0f862a789cd15fd0f7e04b8928879f2c5c1df823114750cbe570832e879b390c34b435d827a2c62101cabb09cd078610181e086b30d741ac43c594aa0bf21e0c1311626208a1c7c38f16310646589812509820642112c61510a208944528b1287730bac0278d1c876f08e46374329847621b2180cd2f060109c61948e4f1cad091e27084ac8463027c29082470461094e25c8ba1088a30ec06280c318fd03be0ec885104e1039607280ef0f32094a1d8cb1904f2323413a42eb85d6338c5538b6b05490d264448a96860b343462983050ada0d22028ccb100a10ad624a8b9680a329541d0401d888a007417380508243048415a439d947a28a439e439b953e08fc57a43918e5a2c4a1c7c82f0ad10e161ad818287071bcc4394381804a09f21bbc30303890db610f894f129608320c1c5290376060a1b5c83b09250d561528ccc815b02b437043499afa33321a3cb17109a1a721a2c4c10aa90cfe3548c02865f2c643178578865b2c6430a878f0dd1043e0878ce3154e2dac1bd430184c234e4553804f1a3a0dea133c30106061ee40e282668173098405c43299ce62cd2192ce7316b90c6e73987ce85872b1c161430d958e3972185ca4105850c166cf8caa85930b246bb400b8592002a12ec25d1ae90c0e12e8d768603097400542ed85da1a6217ec2ed0d4d0bd61768d7285d71ad434842e98d6a0bf2087c10f0d210b9626184e109590b765708ac0839f18a418040dd97c6037204dc019013506be0e781ae84832b845c0402d84822c6200fc01f00590afe54f857a853f0d6c1fd409181de024207cc0df01f105be487816e83330b9c0cc428f92060dda137c8b3122208d2136c9b70dd9099e673829e84c3043c17e40db962e35fc2b680da84a317c45618c28849709740058d770f710906378865684130d1c104423f92122c744ff405b8982016a115c013048108a65348a630c49071e04b850f038e2baa104c6b70ab9080e3d98bce83e70d5c06c40f981f2125412841e796260b6c260838483cb1c245d8870083c33a2c3d9844083af166c42888f0839b04c425341a195c2309a0cec013001a0f1c16341958efe12c454041838a1e119c281418196aa393c3b94179962e2164360832c82e32694026416f8f2a321a0b4cac318d104e60478570826f1464149842d0e5d04b654f839c825300944ab411188ce070c04a40f793d61d2a067c0970b7903264da8650817b28c422640b389861304589883b11fd02b63f3823f162d02561ad84e48107393c58e87cd0d7101ee26984b480ef16642dc4073916a1fda038c799100d01ae02284c1086602ca02dc50d094d013e69786d3049501261aa85fc80832c742228208807328d43004031962603b40418200805b00640108b46804b09bc01284a309a6136c16e8bef094a01044288039089e09b413380490dca12f44db828f005a198433f822b081a08dc11e840f04462a6a016c0c1193e1ad417e825d1962295405c88491aee01040c18d730c42002c3dc803904c209b41fe806d05ba0094428826f094a130c5f780490dca013c71c84e90da634bc6078d1b199e1a3c1818a41058626dc147805b1afe00b47208c350f9e12f435c882f0946134c26d8f391d3e099c318806b0182327c35a82fd04ba32c452a80b9109235dc02081831ae6188400587b90072098413683fd00da0b74012885104de12942618bef00921b940278e3909d21b4c6978c0f1a36333c347830314820b0c4db828f00b635fc0168e41186a1f3c25e86b9105e128c26d8f39089e) (q (ReplayFast.packedGroup 6 0x318a034c32d0886129c26d802a80772c4c58c8431007500c63de818b012a078c4db811a80572c744de8b130982143c42c86c70592185c55d84f714120bdc50b80310402066401584ee80772c4c607402b800600ac42d8451089e26c2017c36f003201a41648241003201a458c82c90c2e1b1c42c8981163a2e6455d89b7153e00bc0e9847108e6119c27b8997088a00ec05181b7015e216c58d8a3516021492034c019059222fc164801900d210c4589406980d222fc58c40699626280a023c9b7153e074c4c0861717321624518837113ae1654268818708ca1bdc09f403b888a0b244c086171732011c1ec813100762c02023c2c91302185c5cc844510860f64246897f160100ee241885a805f185c4c089b7153e074c5cc8997039e04c43a8848305ca02ba00ccb170a56160c0178019007615cc58b8b1906be10ac5898125098206441ad850f01b20ebc0c68cb5072500ee2c18b19005e011c01d8b1c808f00bc5898553163900be2c185731a5e327c1748a55196202e418181c50b0636a46738267162e15b46bf85a51e160b2474f8b131a3a14ec62982c3008e2c745898583163221441648617162e14ac27a823f15c211143de835b05ce11c401783c10a5e143426687990f2e0284606829501620a842e680730349011e74583850a1e0d6c1f784f51e3622b46b48b1d078a01a435c830d06f215541a587e91c9e330c1058ea7045a0274249855705f20eec7968983071a1e0400e8046847b1e04023c3870a2d00be58982930a1e130403d84a709b600bc1d58b7907320b6c66b8317047a08dc2d583111536011c0b14583962e2c743de847108e6319a289c15d0a0e182c0ec8c908a0f2a7c37e86fb0e06326c52741cf936e074c30b898117322fbc42b844d015e073c64d8507052a09e40ec860b11f21bdc3da43db827a147c28988d68633280c3c685c081ef027424940c98c2e20ec07e80ff0b0a1d6c08486790b321c3406480b3063226244be82e10d8a2bdc5148a1100f217d41f880f712b625743a188f885ef216410182f7054229d40db844f07b50b264ff8b1c80170b2400541c9850607222bdce9f07de2c7435c857a8a671ecc1d9853280ef161403b4041962e06ec020457d8aca34022bcc42b16bd118e21584c508c10dd633b84ba83030f340c042d788c60dd416b40e38c2e038a18dc579185e0c6a0dbc67919fd048e58984ad036e2bcc091456983b215a221cc1d914e90d3e1f78578862f16ac1a78316822f045c33841fd9626265c0fe820c84af06bc1048e4304ad04262c28108852710e4149857c89f32c6457084f888d73cc423545579e62155a249cf3116c10c36721830c88ff3ce423f431b8636124a2a3c547092515ee41b87d08af30c6c3ea42f585ea18822bbccd50c41157666f8e94896b12d413945178ef62c721f4c55d163101260248b1286bb0fa458942498b46306a065c4d70a2d00863c480ca801b00840064201849221ec076820082eb0f541ae415b88ce05d20aac15b02ae05522b8c12500da221a0f9c1f300690ebe04781b9075d15be260850d1485157630a8851071e1f7c37a855d162515ae48b89bf0a9d0e2e5c581748713030c0ce41c987120e2c0e483c68ad309dc2e045418b360132234cb19098209ac234862c82131664084450585aa150202ac0550a090ee61b98913058d02e605c83b887af0bc422283d68abb130452143d189ae0bbc1e88c6688bf0d5c22f44af8da212ba2adc61711d9077e0ef820c8ab326dc5bb45559d3e0fbc49f4427884e0bf664f8cb114aa0bf22a8cc25163915162a28a848a670fbc27d445b8a66135c17880331991047e22d811f03e9153655c89b7153e24142a7454597b62a2a2a0c36116e1042633c833d021114fe2ea8c92853b35fc64f8cb105ea0a7229dc2f51b0d0bde3638abb086a0bdc58a453580a6102a136caa104d90bde3bf82f68a470abc291421d818a030c10e452f825e14ba116ce9f07de08b2297c3c10c490bde363885905ed0a766c3829c8a5b0ecc5b744378c32185449d436b86d62c4a1d9c3ef15b10ebe66b83b316a60eba0e0cd19038210da294c8971051149e56e8c888a4b110c6114521962e1e3c46a418f831e08321f4cd1d05ea35a41f44519934a23a228bc4e10fb1144e4de80ae89bb346c6b48cb105f9006600c84dc8a132c4c0cb86a90901137658b802110ee2d6c65042b189ba0ac2283c615105e326a281cc99163113f658b82a9036a227a26cc08f08bd0c1616f84d885d71e6448c8a84844304f41e0822082f305e458b41938c2e064c59441359ad2346c1758d7116260bb409a8304887b2b841ae8c36808314ac020430598a6299c6b4830518a6070421e44f98f1e164a179c2f307de0e32277c35b006913b60028b4689d32c5c6bf856d06aa3462273c1bd11a901de33c875b00ed046e58b878f162e213408d44e5829e03a20b3c295105e059a262c33b098913662158138897717a42974351852a12ec07981bd0f1e1b3c5a48b1706a216aa263c483098e32520bcc79302f10d566978354898b010c1f14051993e014200bc01707d90d161a28b1281cb347437280e486ab2c4c68d86d306a9024604889150c4a243c44e44b59e722c6455b83970969109e21384c487a305141e842759632051c062827489ab2b5456d8b28898b34bc26244cf8fe6) (ReplayFast.packedGroup 6 0x20c74f83ef00623a2c4568f0b1c9e0fcc1fa8555069615cc58b81b5163a04bc14189b70b4a1ae409b8357085611a462882811e360aac25a807b045a088c01b820a808700640138573163a27fc13688590d8e1f1c55d8283136e111409b801702ba16dc245866508a6318c2cf8aa3174a136c1008450806f0ed44c68cc305c238e41fd846d1ad100c60138573163a27fc30b89b7153e26040e98b99132e141c01886c702ba163a018c0270ae62c744ff861713022e644db8a9f03a62c5c0da8512804f2c74589802709be2cfa013c04314aa32c464f82e901720c0c68e82f514362c4c260824b163a1ae47278019004e35f401880271afa10ac1ab80430d8e006455d8d2f14aa32c464f82e901720c0c68e82f514362c4c1258b1d0d72393c4ff8283025e291409489b702ba0fb46078f1b086a28246d580c30992339c785837f010616941368a171ad20d740cc84270d3615ec65783671986145c192855d006d00c658c8da900621854467878f0d0e339c6b4835d069a304c1cd802d0d4a028c1bf8083084e1a6c2bd8e8b08a6330c76480691e36135c17884a9091e286201bc555045a0d2c015c09d093e02ba013cb1d088a010c42c8019157634bc52a8cb1193e0ba405c83031a3a0bd450d8b130982092c35c8e4f004e2c7400c89ff04da00da013cb191b5200c430a88cf0f1e339c6b4835d069a304c048802d0d4a0dfc04189b70d3615ec745802b08a6351476484210412009c6618f1b00d1010e5898b1700fe35fc68e8d6905fa32c464f8a550a76070417480b906060bd4125856d11de0dfc0418e4f0d3615ec0308da9078a2c7435c8cc3064a155400c8b19119e0fbc2d28d2f1d3e0d5c215801d00862c7458b801d08560d5c2228b1300fe35fc68e8d6905fa32c464f8a550a76070404a82e901720c0c17a824b0ada23bc1bf80831c9e1a6c2bd80611b520f1435c8cc3064a155400c8b19119e214430b89b71a5e130474f89811212181432f8765037a1e5c3cc82e7070e145c2ae8ea7045a0e940508f0b01e6146c16f8ba108c60d4411c83b70dde09241cf889d09ca0212050c5a51a5e29546588b1d0d72393c00c8e9f193e127c23f82fb08ae124c04e84991e36220417989fd13f20e0c05040439d16082c753822d074a03a4785851b05be04e449283870a2e1e041c6804281d30fbc24f847f05f6115c249809d09323c6c1c683e5047902860d28e3880c32c5c03f8037962621740978283036a130458e8445026e0d5c215801d18c6303c03d812909b60a04111806118ce039c01b8c7a812b27fc58e4027963a0bbc15e8105004e0f5a03fc17509ea047c52a8cb1193e0ba405c83031a3a0bd41258b170ada35fc29d88ef06fe020c7278b13003205d404a8dab053a1a6c2bd8aa1136e169478584f5025e0a0c0da86171a5e130458e86b9088a11a4501827902e60d5c00e815d050201ec78d82ab0012088c03080e918ce0a8410a80e704aa00dc0b080a100960acc66183250aaa0d2c25a822d04161574745897b130224242ea853f029e2234556807f107e3404096858a80d30fbc74f83250aaa2dbc1d2820b00d105d658e89fe823f094c58e40b187da03140618404812b025448d80b080632c7458c88cf006100ae0158b1308560d5c40c8863035207ca021c0431e36135c082811e806b0ff401a8373189904c630b8a9f026104fe22b8f1b01ed04c64c08b9907b6090c64d40eb9a5e295465885a51e161ae400c8c9f1a360acc18683790aaa0d2c075822d024b127c08dc47f05f2115c249809d07a23c6a075cd1b1a5e29546588c9f0302082c71c825706d635a206cc35909b102c657084a0805f151c753893f16a22d1427d8499005d01a67538b4500d102be249846b080d00be2d2802e808733c43f8847f00860bea004cab50011028608a8caf08c22b1429a40958c2e2b844158785048a1282017c4b1005d01a667887f108fe0be4021c4570b4a124a018cb190f0a214a017c47f092612fa00cc019107a006422e87bd162e2c7416b82c9006206f40e581c3005e2c62018c01908ba1ef458b86c7163a0b5c25c82c9053e2aec01884b908ba03cc0f18269136e2822018cb130f1a090458c82470ac630442048a0904d203ac633402f8c4621341c7834480330b2400c81c31632188c0dd8b17037a21341c78b13098206f427f8ae1114a1292015cb13008606c40b1401980320b24017802b163220bc197402b806200ac09e8b1d09be148c06988d7094e12f401d83e707d6088c5b283f70702140a01dcb1d09be0d6c18e808f0b6a015c5888307061100c60158b1d02ea137c0178acb0592260430b8b99149200ac58e83d502ea137c58c84a308e2189c01782c90c2e326c421848c805f00ac5898553163900ae017847308e200ac58e8c670ae500be00c802b163a1ae46978051193e295465880b905d20c0c36985771c9e00bc1f7835b1d16092c2d28f0b05923a7c3de80951afa158c4db857304821f1c78d8dab19ce0dfc04188ad181e346c12c880107ea330c2aa820b06963a9c11687e9013a124c2ab82f907763cb44c1838d0f0225ec215801706d60dc406c8d6908a607dc28b887d06cd00ae017801900760b245898b1d0062119c14984c110b2185c3c78ae110320894034878f05922b841128b130c2e206458e803108ce0a4c0ae802b09b6)))) (q (q (ReplayFast.packedGroup 6 0x1ab4023837d1a160e240288ab9018a113c2da8a2306ea097c01b8042808f024400c89a5162620ec01280fd01fe17042e780470b0a0f04373884b10c21ccc39b8867032e159c4638bd0812300644d283751626288c012802100320d8c55c89b703060224048879f0d3d014e4ff842300310086012802100a62c641cb8c5a80a7014c0128ae10193006430a8d0b0163113c1ba40958032214428c40698032185428e405393fe00840128c250032185c5118ae116320744501815d00fe26f43ec81d90b9e29b4044402193fe00845708b18806300642568ab901960222010c02500a6298c53d8a7d15aa008449c8b1300322ae4356883b0062144430b89a506ea025400c89a50c2e144458986ad107603fc0648069027a147a04ac85b01122bfc35e87d90eae225c22182cd17f10226044801880432c4c20f801915721ab441d84c30f0612045078a110afe161442d86550fde05f40af83f90042157a018c02514fa298c00c8ab90386117425c803109561fd438e8319028e051406583691036025421a840e812b14ac58b405394ee009600c8ab9004a233c206402593fe025458c89ff036a00940298ba1016102561368b1680a7006430b89a506ea244c55c8095136e2a843d487a30f3e1e9c6268adb15aa014c0488aa1136e006430b89a506ea144455c80c9163e059442d8a351452132c1b689b280a72c4c0ae807f148a1f640ec80530d75009600c89ff1226137c0128b190552137c09e81b5003227fc4898617012a09b44db8aa1052e1ea43d187a709fa2b6c56a85530342140c63b817716260a1c1e78c8513c62774434853905c20e540714025887a12e4012844681d72c6425b812102622c4a074c0af16322b840578b1901d22c5c3bc8ae5187e26dc55d84530db503a61ad8b1d0f7a11c4239842881b3330c19286b881a30d5c0688419163903460688b1704da02bc58c80d1162e1dbc58e8b13008a21343bc893515d20b5406c84730b85034e58c8ae10659034658e89ff015e2c6458e80d30f0a2b840d182e701a1036626080af16322e3c19184a710560f040f240d3815e108c58c40d1815e2c64317885108761e1457087a50a92315458986f5052a011414281e715d102de66186b9041502ce4d28617051102be5698b1c814f3a2c1058532814317b423e40938126100c05040a5962e05c40bc89d48143034405b409595421562048c6bd142a1d5c35540858c1e173a03fc283025e0e041a0406f83b2173a02bc34f00ad01a6589801906ea12042c2846480af2d44105852d00550146589845d05be142c25c837d08560d8c2bc86190902104405284ac808f19e400c85cb0bda045a021c85b162620ec00c8aa1136e048c57b80cb03bd00de2c283190eb602ca01ac5a5005500c622e8b74804f295464f8cb1035e082c727898c804b26f4256401980322c740138573004a00da00cc019136e2c7458c89ff008600c421e803516e612e458e84df006e0c1406284ae806b2c7400c89ff087a2e8428d84df040e26dc58b84fd055206d4023805100ae2c4419a833706720efc3048035003e08c42988b64808f2c7426f82070032197c222822707f900c652a8cb1193e0ba405c83030062346c17a824b1b56339c1bf80831c9e2c6458e89ff0032011c13681350d3615ec78580691d160fd42aa834b008604f426f82070b4a1ae4222814306ae10ac1e882ff1862034c78d87e908fe0be422b8493013a08b4105898d198638e4037828d061e029c26e83b5078635f41f383eb173a264a034c019008e2aec58c8043027a2c7426f820713fe185c4db8027153e26045b981d308162e6456d8ad518ee06f45248503094e113464d80e3052a20e404c892d030a2bf44ee82af142e14f452881990436093c2e440479632010c0348b1d09be081c27e8413162e06d41548143085600dc2d5866b0202210a021cb1d00862e840588b18808729546588c9f05d202e418180311a360bd41258dab19ce0dfc0418e4f004e1b4c69782590d3615ec58c8b1d13fe169435c80191e16010c74583f50aaa0d2c023826d06a6330c105822d093e046a023ca551962327c17480b9060600c468d82f5049636ac673837f0106393c01386d31a5e096434d857b00863a2c58c8b1d162e35fc2b680ea80873c2c52a8cb1193e0ba405c83030062346c17a824b1b56339c1bf80831c9e009c3698d2f04b21a6c2bd8b19163a27fc2d286b90032010c0ca816f0f8e1b1c42c8353008e330c4bd83250aba1554116834b0249010e0138b1d1e1629546588c9f05d202e418180311a360bd41258dab19ce0dfc0418e4f0da634bc12c869b0af6169435c8b171afe15b41598cc300c20c942ae8555045a0d2c24f8b19163a169400c83d108fe010a034cb17036a13f409e8b1d09be081c0138143040a090c21b851f042e326c52440618da634bc52a8e4f193e25ec28b80fb1ad100c60138573163a00c4012803680a3067c28d80d90839010e09f82f880632c740188b1909be130417f4031804e2c742b98031004a00de58e83ec8063009c2b98b1d00622e8405840318032009c2b98b1d13fe185c4db803115761b1c42c826d00862b6c56a815d148a122c1018a090b3e16645088a0f10b6100410b844f133e11443f1885d077d00c601386d3193e32c452a80b905d20c0c69780510aee092c6d58ce706fe) (q (ReplayFast.packedGroup 6 0x6458c8ab9136e04bc141804d0c2e26940008375076210e40444035806a0064028801904de01cc631800d09c606fa028c051002e2c7400c84c101221304141812f000601b40da813b12260a5c2158ce115460b2a048c00d01222b8406a8913052e10ac55183290b9a052c2534091963a0064260800d037e2b844898297085633841458aa3062a16ac19982d5011e016a028cb1711fa000c006403598c62c62014cf0b1e3600d200fc01f00a210bc060841a803f007c014805180a22c4c369405180a226f45014051803e2c7402881b500fe07644bb812f050635146a182d10032045455c8a450112085c1df80911026031c23c40918cee006458e88f1088a167c394845080a3291458b801915861b1c58e815d12ee1a0c58a8caf066a006458b8ac3002e130414184e700a1007e00f80910032000c5874091963a000c00f80910bae251c00f409195722aec58b8ac5022a04ac230401f81222c7400c86d3162625344bb8ab9136e007c0de80950006024400f81bd136e006455c8017163a1b4c5898283129a0454095807f03b202ac48989a50c2e2a3c01c8aa309d902ae3698b130122005c58e801f037a01fc155801915720a4c4db8d451a86044c4a68977071202ac21581ad042e0e1c16d810f06ae0ed2055c5b301120ca41c584691546083c2b584e2812b2c5c3c780950da62c4c00b8b1d003e06f400c8ab909820a0c08a8217077e014204ac4690111014610b838705b62c5c3698b1312ee04ac6a1809503362d240a6842b063d007e4db80191572005c3698b13050635146a1805111aa06d400f86af0006151460089130772031c0588bb4814b2fcc05a82be812b2c5c36388590bce1d12004ca3f001102465698b1c810b244c14b4081934a16642f8867480df170414a806580de09e202bcae100522c6463184e1003226dc52280010fb2013600c8ab9136e185c4d2837501122c742cc85cf014a07640da807e80432b8458c8283157226dc0978bd7153e266c0de8341004207644d287d90a6a00e628c8cf680532b8458c8ad31639008e1928f1b0b4a015a010c633102609ca00dc13d04fa292a001cb1d15a6000a007c85b132e083435e80ac8007006458e8ab9012226dc014803916260214001885b0036003c558856701122bfc3ec88970101003e088801b003202540108b1d012200a4001885b00722c4c1b189b7157210ac287808915fe042c10c80cb0d7a1d5c15081fd0ea6130c5798acb049a003c2388147077e2b7c42181f500ca08aa00dc00300722c4c00c8b1d012200a41b189b71572216458b8183011203c406587d90d521cdc12d84c315e6003c2388c668007008404280391626005c58e80910032070c55c842b0a1e0d8c001867900d2166403b811d0b9e341c02680a303b22c5c3428275030616d400d88f903d21ccc294401b8b820a5413c814515562b7c16a82e3168e008c00d40858c32185c1be403980322c740488029136e070c55c807f02b605740ec87d9011201a42e7861918b500a633b85e906ea0b6430c837c8043008405580210186186400c806d038600a42e78c9b0072076414a827905aa2aaa01cc021018a030c30c801900da2c740e185cf1936076414a8279028a1a32014c0290042031406185b500322ae44db8b1d00720214085808881570e5c589408590b6083406586a909562bcc30640298042186400c809106e9008600c8b1d004219dc2f482d90a85008600c8ab9136e2c74010802900320a3c04a81c3016601a462d80ab15621b8c24b8084816700a42db8019157226dc1478b1d10b600e404480cb0d7a1f643548bd9094e091c22181470b6a084c5fc8a7d0166150a010cb1302b6057462d87d9004102ae2b4848280732c74233803908b2292204dcb13098d009e00b8b130da6346c6b48026812b2c7410e83ec812300642d7405580aa0812014cb1d001a00a4238847318cd020647c873b183100a658e89ff001a00640e18b2500520d8c21583d30849017e55d834280a7017c14b401386e211f2007c145001e004c5c44051936e218a023c3570831010e21783ac80832c4c148804509820204365816280772f9404b8d16806f10bc1ef400d86de2c64006855116261b9430a882f099a060c4278b16801b2c64034836f002e26dc58c861500322ae40068b1d0a1e00dc4db8b190c2a006401d8241109a034c58984c10886160201dcb19003226dc30a8ab9163a2c5c01d80170a1e06ec19484c1003202544d2803110b6022423881eb0432032c15083bf00b60cc4126808f082a16a424e403b8ae62c4a01bcd0b0192113c42d808910a215cc290848515fe08643ec80cb162606ec19482a1077e28f4260824d088623c424e83f1099a08a433e89310312087c0554025812a0222006cb19001a0f5458e402180d20222006cb190042003458e85531626233c40a400d801a154c58e400d96262c744ff8b170f7a2c64010882f15c2167400c8913134a2c7426f8b17037620f44db842b08e213dc00684b3097a2c7426f8b1700820ac401d82a70445003625381cd01c205041108825175e026c53482c5001a21542d381d505c216c457b8a9700962854463819680431864311837c802f2c7401280531632005c1cb8c5a802f009400b861906fa185c00bc9ff006e2c4c00c8021002e02ca01bcb13107600940298b190032) (ReplayFast.packedGroup 6 0xac00189b7003a2c5c0108b130086006455c8a9f00ae14d4215861713022e6458e81b5002e12e416f851b0af200c40018b130c2e26045cc899700322c3c4ba828f0b6e2df401b8a310a120a5455b83c103fa1c642b2855a806333844458bdf0b5604241248477006100ae78580331c7232c400180191c9e005c00e8b170ada017401b8dab18a600fc06d88ef0d36014c6b4848706fe020c66180731a5e2c7435c86b1003e35fc52a85a5193e01842ae83b30696133c0154033800600645be89b70b12270401980bd0af9015e58e83d0808727fc58e40218006006458e8b0f16fa00dc0da826b02ba29140108445018a010c5da401d803a27fc58e400d801a0b1a00ec019134a185c00e854100f9007600189b700322ae43638b1d00ea2fac004861700ae216447e8b19134a244c2f88169141a28f416c85370a8219ec108840b151e00743dd84d518c60db419f8b12803b000c00c89131572158c3a281ef09aa007203ec0030032225430b8057112e01f410682a1136e2ae43638b1d00ea2fac47e8b190be2126c2ac825118c60624589817100122c7400c824d067a0b641ce821080fb006430b806e80eb006430b8a13134a216450a803880bb32c400b8d690032327c52a82ed0172346c68e88f50ae61b4c6be8119074201746974073863601a202bc67900ad01c6589858909020ae414a827903b2269401c406f934a0dd2007c10b0d52003a02fcf1b1e16169402f406b800e3b22034ce8b07de1102033ca3b0a2a21ea027cb131a36098c02786d31a5e0a9408c84e880bf1fa407b803a80ab015458e405d8ae2048201dc03b000611fa02cc92300dd010602085cc80af216404040438086072200dc1b5003500b60168b1880a7036458e4051816e2c72022c04310b900ee01d82f8808702bc00b404181a2005a01fc0171ad20ba412e403b8006115a01bc54d0031003631880c71631000e0068037162e00fc427878f00822b84001803a8083294c58e403f80062c6201dc617000e0e4201bc00d085e143c58e800d06de022c4ab80d709d500d655c8a3f0a4d00ce518847a804b269425d401d88122e5a003c00716320094005cad31639001e00e8b1d004a10cc14280d100662b8400589b7069a2c5c01a801d163a0094219828501a201ac019800b15c20d3458b85ab136e0a4402284c1000e028c0de8067154602145478ac5011621e4117850d00fa118201ac92f122a2a8c04b803708bd00764db800b00662b8402f8b170c5e009401d80c1005a105c5a680bf05222c7400380a3012e128402081bd02a2014400380250146002c0198b1d007618bc570804102a206f42508137018200b420b8b4d09b6134c26b801d0bd209bc55c80a101962274043818e803b025c02f8b17006e0a4400e8043040a00fc56280350a9e08dc1118bf2807f00fc50c8b0306420c9c0d580750445014602e8051082e2d34042805302b20afa028c05100b2286415081a50de6166c3c5405195460afc05488a080832b84250805f162e15140df8845158a2db443c80e7119100ee0128b1d088a0ffa01bc29101da16fc4228b6c806b2b1442f81bd03b500b63cb802c80672c74019802501d2071a019c033004a00d405d80bf1192001c0a88001113a06f400180370006015c00381510002227423780250c5e028c27984e310f219140eb40378b6a05b427c8b16806b009422283fe80670094019847108e60dbc2144033800621442a4818a80170094005805115a62c72005c00702a60094428896f12e225a448d879709c603742cd86430cd9001e0038797001625a42ff845280170094003878505221e3c58b87990f2e06f458e829b001600d416e88c300d6069c0194035806e001c012832b00162a7c3c2878f162e06f4148829b085e00d43cc8797163a2b841ab89b70bae1d9402184610b9a13040bf83a9007627c44f989e907060692019c3a9168d002e0038025006e0cac7858785026e1e3c58b81bd05220a6c0678cb104c200d418083771a5e002c2b68d7f1ad223d4477837f0106393c58e885115c23a2c0208007004a00dc3c2878f162e06f4148842f0f322c7457089a50bfe138c4028b9704de2a8c01940419d3e11141ab83ef15a6116c4568da91e36314c2d283f50aaa0d2c3f4804108fe0be422b8493013a08b405b83fb01ca0dea021c2e704762b140ed4041803a350c6a2812b035a0e1c0d984610b56027c0498531164d00ce19485cc800f2c74012800715a60142003cb1d004a2b4c012862f10a22b8436e80a5004a00dc317885115c222943438b1d00e62b1436e8bdd150e2ae455a81f103da2a8c396899f0066134c26d8091012a025c54f8299008603d4170842f06ae0b9c09b8bf30082088c003858c806725ac01b8025163a01cc5708bdd150e2ae4562844500d2069c01982a110ca05ec03840698d0e2c741ab82e7004a10bc570862f0dba2a8403440a58c8a19ba04acaa30bb10246570862f150e1eb436e407395c21512038cae100e21922034caa3012e02944578298806f01a436380370f1e2aec1a34037963a01a401280e9037614ac45f803680d301a458b403786de00dc59281c7015210a2034c025059e1ef2028cae110a218dc1d14035963a154a012c02500690036001800c804b014400c8b1d09ae26dc55c80cb0c4601a40124051963a135c00c89b70196))) (q (q (ReplayFast.packedGroup 6 0x34744288d7f00020d8444e84cd052a00347858b5100be2dbc1d9805105fa0a32006c0170536004400a851b0da213141698b46800b002458e85050ae62c4c00e8b17000a06e42b7400580122c6458e8013000a002458c8003163a141400b801d162e15cc5898105003200d44288615136e2ae45518a990036007c55180091632000c58e850509ae15cc5898007002e04dc21584c1003a2c5c5e584ad00b6129c1f48489011e0d94006829519ae302c21f8449067605242788c06803f00b402b81f7113a083c2cd88a3099a07d446888cb052a0c140fd81d707ba19dc15d4013919e00242b98b1300d62c6400180171ad200fc243801d01b6017458b856d11de0dfc6d48c5305863a2c72783f500d235fc68e8b1d0a0a04144db80191572013417e828d00a20ecc5b7869510a218540028919113a133441a80350b4a00b4029820f03ae07d433b82bb0c820c1406e8f0b093e00ec249849903c225ec46888cb13c900160048b19163a233c00c8ab900122c640308897122e2c740018573162600d430a801d162e26dc00b8043037a006c11a8883119a23444698005142a1af45068a3d042219443268099052a1b3c1ee8c0a800b007458b80091632000c2b98b13163a006455c8061122e26dc02181bd003608d446988d1119a220c00b8a99006a214430a8005174e17a400f801d162e002458c80030ae62c4c58e80191572018400d8917046a23145518897020a10ac33c85f300260ada00fc6510c9a026414a86cf18160c4c1ee4005803a2c5c0048b19000615cc5898b1d00322ae40308917136e010c0de801b006a214430a801f15462c4c00c8897122e037c082842b01fe00143e28021118a004c15b40219546005c589832915322c74003842b0032069c45b80410b5622ec14a8cd7055a0ef404c827f0a6e0b04325401f8be6006455c8061002e245c4db8043037a2a64549823511062334469864d0ca20a5441380990d9e302c07a85370b19006e28281a7001a15ba009c575002604cc1e38ade80272c4c2608a42801f26dc00c8ab915fe274402f400d88562a8c00b8365075d0026015801d162e06d400b89b70032006c0118027163a162451880290062003400481030d52003c3ab894110e2158452785971106232c37388f915460a5424a85ed03fe11544ff8a61134a3122004c0090032009c58e801d162e00ac00d802300520084036800d036a00c45188589136e27fc4d2898506e201c435180130142007c00c8027163a00844db800915720774043401f8be628740174009804e2c7400e802b0036008c0068a31136e0f044ff8025003e0ae44208705004e00ac00e801b0046006458e8029162e00840da80310b1228c41e0887113fe2614004826500da00344db825b0d4600cc51885890032283c51e873d11e6231446c88db0be608342db80f90a021942019c013005e0d240468a9303250096013801d0036008c00c8b1d00522c5c0da80310b1228c41e0887113fe00342f98025041900be2f9820d0b8e3052010c00d0036009c5188589003a00ac0118b17036a26dc00c8021078205140a3887107962694004801f108209dc0ec8519062600e41a482b9011a2a4c3828193147a1e6a010c01d162e06d400d8023004e00a401880190b1228c413d84810d521a8c077800d163a26dc55c89ff00de004c044842d09ae290c2cf8474803f26140048a310b1226dc53f8b0d00921d741088348801b007458b81b5003600840158f0b0046009c0148031002e35a401f848701b601742b688ef06fe327c02782c31a3634bc1528019163a1ae451885891d16007c6bf8a550c32185430b800d033a152c6d58ec906c20f241fd8cb115560c3412b827b06f2082c240802f0d521b7a018ca31003201dc46288d901f200c430c861111f2026a018c077118a006446c80f90b6e23ec47b88db0eb619e44918a310b1226dc55c81271256194401883c10906096c03c86a30aca2a4c24a804480630a5403280188053007400d8023162e06d409e84370062009c00c8b1d003a006c0118a31162e090c0da82a911ae00a421b80330cee00944ff4027963a007458b81b50036008c01382a90486235c09e851f005210dc00c8031006619dc01289fe8007000c01b402f800600ba030c0030ad50166001854480af000c175405580060f82029c00305690136001854e808b000c544404380062a12019cb17136e006455c8089020e124424785a700c608340028054806300642e7873900b100a658b89b7003203f4081800f17821cfc3ec8107091e08ca013cb1d07a2000c01080171ad200fc243801d01b6017458b856d11de0dfc71c830b1d1600ac785801b0046327c027827100d22c7435c8d2f1a36007c6bf8a551962009c08683b3079a0d2c014897b014d008e58b81b5002e26dc00c84c1050604bc0ae80450526291463187d9163a01fc03d84db0546019c0118b1d003227fc137804c8047069c49a815502ae33842258b488037000c00b803f003a036c02e8b170ada23bc6bf8d691626347417e8d1900320a0c00d8d2f193e295400f8cb1021a0c3458e86b9090e0dfc161806b00563c2c0108e8b148a008c7278cc280572c7412940218006006400b801d162e15b401b8dab1ad235fc0108b1d1626346c02180eb06aa0a344c08b0f153e26dc55c89750b6e0a3c02b8f1b0a6a) (ReplayFast.packedGroup 4 0x10ac00b8d69007e121c00e80db00ba2c5c2b688ef06fe36a462982c31d16393c1fa8069163a15cc589806b10a218544db8019157200b402b800100c2014c1ab889d041e133414a829b001a00242b9801d162e2c640018017007e036c02e856d11de36a46298e8b1c9e0fd468e8d7f1ad20ecc02882fd051900365b7869500be0b7c28d8305098a1b441da8b47019a0e9a000c009163226dc00c8ab900ae001400180171ad200fc243801d01b6017458b856d11de0dfc6d48c5305863a2c72783f500d22c7435c8573162601ac01a88510c2a2a6400680091632000c00e8b17002e15cc5898aa3065200044db80191572015c30a802d000a10ac6b4803f090e036c02e856d11de0dfc6d48c5305863a2c72783f500d22c74260806b10a20a5414d816b0082021c0078017007e036c02e8b170ada23bc62980031d16393c1fa8d1d1afe35a41d9805105fa0a32007cb6f0d2a003c02f889701e607e418283e303ee227404c850d009600f42cd88a302ce10741f888cd05a23402006c4cd0dba2274532889700aa2bfc07c853913a23c2c5a8805f16de0ecc105898d1c722ce4466864c8003002458c89b700322ae402b8615000a15cc58980030856005c6b4803f090e007406d805d162e15b4477837f1b52314c1618e8b1c9e0fd40348b1d00d6)) (q (ReplayFast.packedGroup 1 0x2001c001000e2c4c00585728003002458c8b1d119e00040de80091632185400c8ab9005a1a9424a80588003002458c8b1d119e00140048b190006) (ReplayFast.packedGroup 0 0x58e8003008e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x804a00000400000008000a00000000400080008a024000020000040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x804a00000400000008000a00000000400080008a024000020000040000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x804a00000400000008000a00000000400080008a024000020000040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 53, 74, 77, 85, 87, 91, 107, 122, 157, 159, 175, 206, 229, 231, 234, 243] 0x804a00000400000008000a00000000400080008a024000020000040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j5.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
  · change Q7.OrbitH7.ext p d 103 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
