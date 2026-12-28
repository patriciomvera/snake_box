import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1021842f851) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x13e2744d81b) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1021e43a859) (leaf 0x114621440))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1ee39c5b8a7)) (leaf 0x15a2ac5288d)))) (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xe21bc3584f) (leaf 0x12f82e))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0xba1340e80d)) (.fork (leaf 0x1c22844f89d) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x19a2b44688b) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xc6d8623e)) (leaf 0x16a2cc52895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1d21c434867) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x2023f4768bd)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x2022043f841) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xde13c25847) (leaf 0xb6565234)) (leaf 0x1622bc56891)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1e61d439863) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x20230440841)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1aa2644a893) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xd5da4246)) (leaf 0x3e85f0bc1762c85503a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 6 4 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(inc h 1 6 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(inc h 10 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ca334648c5)) (.fork (leaf 0x103163) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1422744d895) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1c23746d89d)) (.fork (leaf 0xf61cc2d83b) (leaf 0x1378be))) (.fork (.fork (leaf 0xda17426845) (leaf 0x1be36c678cb)) (leaf 0x1622bc5588f)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1e636c698c3)) (.fork (leaf 0x108a0f) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xf616c1d81b)) (.fork (leaf 0x16629c51883) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1d239464869)) (.fork (leaf 0x12223c46889) (leaf 0x13766727e))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xce595242)) (leaf 0x1f22e45b8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1d636c6588b)) (.fork (leaf 0x1d61bc3584b) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x6a054)) (.fork (leaf 0x17e27c4d81f) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x15226444809) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xbf57723a)) (leaf 0x1762d459893)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x134838))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x2023fc4087f)) (.fork (leaf 0x1762b4558a3) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1de3ac678af)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14267d284))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xdc5b1360)) (leaf 0x17a2b44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(bitC h 48 0 1 (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 8 5 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 4 3 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(prev h 12 5 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1a632c61883)) (.fork (leaf 0xd619c31823) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1b627c4d893) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x11762726c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x17e2ec5b8b3)) (leaf 0x17a2b45288d)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1b635469853)) (.fork (leaf 0xde19c2782f) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xbe15c0f817)) (.fork (leaf 0x1422744c821) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x10612b) (leaf 0x1d239c728c9)) (.fork (leaf 0x15e27c4888f) (leaf 0x13466127c))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xca58d240)) (leaf 0x1ee2dc59837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1b63346588b)) (.fork (leaf 0x1d61bc3686b) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x2023e470881)) (.fork (leaf 0x1be2844f897) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x2023846f8d9)) (.fork (leaf 0x14622c41803) (leaf 0x125643484))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xba56d236)) (leaf 0x1e22c457891)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1ae34c63897)) (.fork (leaf 0x1e61ec39863) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x10c145) (leaf 0xf61cc2d853)) (.fork (leaf 0x1d22a452889) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1e23bc758e7)) (.fork (leaf 0x13e2644b893) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xd95ab248)) (leaf 0x1fa2f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 86 [82, 94, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 2 (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 7 4 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 2 7 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(inc h 11 6 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1ce1bc33863) (leaf 0xeadce252))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1422744681d) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ba3546689d)) (.fork (leaf 0x1021f43d85d) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xb255d2b8)) (leaf 0x3b85f0b015e2984702e)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1b235462895)) (.fork (leaf 0x1021c428831) (leaf 0x106605262))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1d632c5586b)) (.fork (leaf 0x1a22c448889) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xd1d9c336)) (leaf 0x17e2ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1be33c6584f)) (.fork (leaf 0xe21b43584d) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x11620c05803)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1962ac45883) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xc357f23c)) (leaf 0x1e62dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1c23646a859)) (.fork (leaf 0xfe1dc39857) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1be35c4f897)) (.fork (leaf 0x1762bc5588b) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x102131) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1b22644a889) (leaf 0x145683286))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xdf5b736c)) (leaf 0x1fe2fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 0 5 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 9 5 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 5 4 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 0 (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(prev h 13 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x18e31461883)) (.fork (leaf 0x1021842c851) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1b62744d88b) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1b634c6589b)) (.fork (leaf 0xfa1ec3986b) (leaf 0x115623444))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x17e2ec578ab)) (leaf 0x1da2b45582d)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ae35469893)) (.fork (leaf 0xfe1bc3584f) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xde13c1780f)) (.fork (leaf 0x1822844f891) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x15a2744680d) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xc8589310)) (leaf 0x3d05e0b816a2c852094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x19e3346588b)) (.fork (leaf 0x2d03a03c0700d219832028) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x2022043c841) (leaf 0x13a844))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xb8569236)) (leaf 0x1e22c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1b235c63857)) (.fork (leaf 0x1e61ec3b873) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xda1ac2684b)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1da3ac728ad)) (.fork (leaf 0x16a2744c895) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x124898)) (leaf 0x17a2ec5a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 6 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(low h 52 [51, 50, 56, 60, 20, 116] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(inc h 2 3 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1ce324638c3)) (.fork (leaf 0xde1a433863) (leaf 0x1298a2))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x17a2744d81d) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x102a03) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1be36c6b8d3)) (leaf 0x17e2bc5582f)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1b235469895)) (.fork (leaf 0x1021c437869) (leaf 0x131832))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x15a29416825)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1da3ac6586b)) (.fork (leaf 0x14224446889) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x122894)) (leaf 0x17e2f45d8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1da3746684d)) (.fork (leaf 0x1d61ac3184b) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x2402803004003004)) (.fork (leaf 0x1be27c4b81f) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x13623445883) (leaf 0x13c848))) (.fork (.fork (leaf 0xc214427811) (leaf 0xc157b2f4)) (leaf 0x1762dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1b235c6a899)) (.fork (leaf 0xf21dc39867) (leaf 0x110619430))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1762b45582b) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x114a27)) (.fork (leaf 0x1422644b889) (leaf 0x1438d6))) (.fork (.fork (leaf 0x10915d) (leaf 0xdd5b3364)) (leaf 0x1822fc5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 87 [85, 95, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 4 7 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(bitC h 45 0 4 (by decide)),(prev h 12 7 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1aa334628c3)) (.fork (leaf 0xe61ac31823) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x17627c4d81b) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xfe1ec3583b) (leaf 0x118629450))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1de39c678c7)) (leaf 0x17a2b44682d)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1822844e821) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1f23a473869)) (.fork (leaf 0x13e23c4580f) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x121812)) (leaf 0x1822e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1d636c678cb)) (.fork (leaf 0x1d61b43584b) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x85)) (.fork (leaf 0x1be2844f81f) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1da3a4728c5)) (.fork (leaf 0x18628c41803) (leaf 0x126e4648a))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xbd5732e4)) (leaf 0x16e2d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1ee37c6b897)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x10de14266))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xf61cc35863)) (.fork (leaf 0x15e2b4558a3) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14167b284))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xdb5af24a)) (leaf 0x1822f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 29 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 3 6 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 12 3 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1d232463889)) (.fork (leaf 0x1ce1dc37867) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x2023e47b8d9)) (.fork (leaf 0x13a2544681d) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1021fc3783f) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xb4561234)) (leaf 0x2f8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1e61dc3a873) (leaf 0x1328b4))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1622bc1882f)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x16626c49883) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x123896)) (leaf 0x3e85f0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x19e31c4784f)) (.fork (leaf 0x1da1b43584d) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x12222408809)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x19a2444688b) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xc4d82302)) (leaf 0x3642e85b0b416628849032)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1f23646a859)) (.fork (leaf 0xfe1dc2b837) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1d62bc5582b) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1e634c59873)) (.fork (leaf 0x13e2744d893) (leaf 0x146685286))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0xe05b9370)) (leaf 0x1fe2fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 1 2 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(prev h 5 7 (by decide))⟩,(low h 89 [90, 91, 93, 81, 73, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(prev h 13 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x2023045e8b1)) (.fork (leaf 0x1021842e851) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1b62744d893) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1be36c6985b)) (.fork (leaf 0x1021e42c839) (leaf 0x114e22442))) (.fork (.fork (leaf 0xd613425843) (leaf 0x17a2ec568ab)) (leaf 0x17a2b45582d)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ae354698c3)) (.fork (leaf 0xe21bc2782f) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xda1341680d)) (.fork (leaf 0x1822844f899) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x19a2744888d) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xc758730c)) (leaf 0x17a2e45a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1b633c668cb)) (.fork (leaf 0x1d21e434867) (leaf 0x12b826))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x2023fc7b8df)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x2022043e841) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x11b806)) (leaf 0x1622bc56831)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1be3646b8c7)) (.fork (leaf 0xf61dc39863) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xde19c27847)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1aa2744a893) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xd65a5348)) (leaf 0x1822f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(prev h 6 5 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(prev h 10 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1ca354668c5)) (.fork (leaf 0x10a163) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1f23dc738b7)) (.fork (leaf 0x13a26c4a81d) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x14210410811) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x2f43e83f07c0f61a82d03a) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1ba36c6a8d3)) (leaf 0x1de2c45788f)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1b2354698c5)) (.fork (leaf 0x10c16f) (leaf 0x103e00260))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x14227c1081f)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1de3b4758cb)) (.fork (leaf 0x16224447889) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xcf597242)) (leaf 0x1822e45a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1da344668c5)) (.fork (leaf 0xf61ac3184b) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x2102202402803004)) (.fork (leaf 0x13e25c4781f) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1922a444809) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xe214427849) (leaf 0xc05792f0)) (leaf 0x1e62d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xfa1d439835) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1762b45588b) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1de39c678af)) (.fork (leaf 0x115197) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x2b83703e0600ba1682a01c) (leaf 0xdcdb2362)) (leaf 0x1822fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(bitC h 48 0 4 (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [8, 32, 80] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(low h 61 [62, 63, 53, 45, 29, 125] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 8 7 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(prev h 4 5 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(bitC h 10 1 4 (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 42, 62, 14, 110] (by decide)),(prev h 12 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1aa324628c3)) (.fork (leaf 0xe619c31823) (leaf 0x1288a0))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1b627c4d88b) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xfe1ec3985b) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1ba354668c5)) (leaf 0x1da2b45288d)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1e635469893)) (.fork (leaf 0xfe1bc2782f) (leaf 0x1308b0))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xee15c1b817)) (.fork (leaf 0x1c22844e891) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x7a0c41682b) (leaf 0x1d239c72869)) (.fork (leaf 0x15e27c4788b) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xcb58f240)) (leaf 0x1ee2dc4b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x1b633c658c3)) (.fork (leaf 0x1d61b435863) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x20238460881)) (.fork (leaf 0x14227c4781f) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x14624c41803) (leaf 0x126645274))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xbc5712e0)) (leaf 0x1e22c457831)))) (.fork (.fork (.fork (.fork (leaf 0x10311b) (leaf 0x1be35c63897)) (.fork (leaf 0x1e61cc31853) (leaf 0x10d613266))) (.fork (.fork (leaf 0xae12423843) (leaf 0x20238440861)) (.fork (leaf 0x1d22e454889) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1e23bc738af)) (.fork (leaf 0x1ae2644b893) (leaf 0x142854))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x12581a)) (leaf 0x17a2ec4e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 30] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(inc h 7 6 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 3 4 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 1 (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 94 [93, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x19231c62889)) (.fork (leaf 0x1ce19c31847) (leaf 0x12a824))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x17a2844e81d) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1021fc3d86f) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xde14427847) (leaf 0xb355f2bc)) (leaf 0x3b8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ea3746a895)) (.fork (leaf 0xf61dc3a873) (leaf 0x107607262))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xf61ac1d82b)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x16625c49883) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xd2d9e33a)) (leaf 0x1762cc4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x19e32c4784f)) (.fork (leaf 0xfa1b43584d) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x14620c11803)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ee3a473867)) (.fork (leaf 0x13a2444688b) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xc3d802fe)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1b235464859)) (.fork (leaf 0xee1cc33837) (leaf 0x13583a))) (.fork (.fork (leaf 0xb214424809) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1762bc5582b) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1b22844c889) (leaf 0x145e84286))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xdfdb836e)) (leaf 0x1fe2fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(prev h 0 7 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(prev h 9 7 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 5 5 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(prev h 13 5 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x19631c61883)) (.fork (leaf 0xe61ac33863) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1b62744d81b) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1b634c4d85b)) (.fork (leaf 0xfa1ec3983b) (leaf 0x1368bc))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x17a2ec5a8b3)) (leaf 0x17a2c45682d)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1de1bc3584f) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x13a2540e815)) (.fork (leaf 0x1822844e899) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1e23a4738e5)) (.fork (leaf 0x15e2444788b) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x120890)) (leaf 0x17e2dc59837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1d6334658c3)) (.fork (leaf 0xde1b435863) (leaf 0xf15db256))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x2023fc60881)) (.fork (leaf 0x14227c4d897) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x20220430841) (leaf 0x124e42274))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xb956b236)) (leaf 0x1822c457891)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1b235c4b857)) (.fork (leaf 0x1e61dc39853) (leaf 0x1338b6))) (.fork (.fork (leaf 0x102145) (leaf 0x1a233c2884f)) (.fork (leaf 0x1622a453889) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0xd85a9248)) (leaf 0x17a2ec5a83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 2 5 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(inc h 11 4 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1ce35c648c7)) (.fork (leaf 0xde19c31847) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x17a2844e88d) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1fa3746d89d)) (.fork (leaf 0x104a07) (leaf 0x138840))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xb155b2b4)) (leaf 0x1de2bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ea35469895)) (.fork (leaf 0x1021c437831) (leaf 0x105e04262))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xee19c1b827)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1a224446889) (leaf 0x140850))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xd159b244)) (leaf 0x17a2ec598ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1a233c4784f)) (.fork (leaf 0x1d61ec3582b) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x19623c45883) (leaf 0x12be50278))) (.fork (.fork (leaf 0xc214426849) (leaf 0x11e88c)) (leaf 0x1e62ec5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1c23646a8c9)) (.fork (leaf 0xf21dc39837) (leaf 0x11161b268))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1ba3544e895)) (.fork (leaf 0x1762bc558a3) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1b22644b889) (leaf 0x144e82286))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xdedb624c)) (leaf 0x17e2ec5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 0 3 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 9 4 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 13 3 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ca354628c3)) (.fork (leaf 0x2c4388350660c818c21022) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1ea3545a875)) (.fork (leaf 0x1b62ec4d893) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xf61cc3585b) (leaf 0x118e2a452))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1ba36c668cb)) (leaf 0x1da2b44682d)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1e635c698c3)) (.fork (leaf 0x10416f) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xbe16c0f81b)) (.fork (leaf 0x14e29451883) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1d239c54869)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xcd593242)) (leaf 0x1722dc5a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1d633c6588b)) (.fork (leaf 0xf61bc3582b) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x87)) (.fork (leaf 0x1be27c4d897) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x15224444809) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x11d80a)) (leaf 0x1e62dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ae31c4b857)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x10e615266))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x2023e440879)) (.fork (leaf 0x15e2b45588b) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1ae27c4b893) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xdbdb035e)) (leaf 0x1fa2f45a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 29 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 8 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 12 4 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1d232462889)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x17a2744681d) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1c237c6b89f)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1398c2))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xb5563234)) (leaf 0x1622bc568a9)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xf61d439853) (leaf 0x10960b264))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1722dc1c837)) (.fork (leaf 0x16e2bc548a7) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xde0bc15827) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x13a2644a893) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xd4da2246)) (leaf 0x3e85f0bc1762a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1be33c4784f)) (.fork (leaf 0xfa1b42682d) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x15222414809)) (.fork (leaf 0x14227c4e891) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1ee39c638a7)) (.fork (leaf 0x19a2744688b) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x11f88e)) (leaf 0x1161b3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1be3746d8cb)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1da394568a5)) (.fork (leaf 0x1d62ec5588b) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x17627c4e89b) (leaf 0x144858))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0xe0dba372)) (leaf 0x1fe2fc5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 1 4 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 55] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 10 4 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(pinD h 6 1 (by decide))⟩,(bitC h 24 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(prev h 13 7 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x17e2bc4f83f)) (.fork (leaf 0x1021842e859) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1762744d893) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1be36c698cb)) (.fork (leaf 0x1021e434859) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1622bc568ab)) (leaf 0x15a2ac5282d)))) (.fork (.fork (.fork (.fork (leaf 0x10b115) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xe21bc3384f) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x13a2340e80d)) (.fork (leaf 0x14227c4e821) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x15a2744888d) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xc758723e)) (leaf 0x16a2cc52835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x19e334658c3)) (.fork (leaf 0xf21a433829) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1be36c6b89f)) (.fork (leaf 0x2022043e871) (leaf 0x12263d272))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0xb6d66234)) (leaf 0x1e22c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1e61d439853) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xbe15c27847)) (.fork (leaf 0x16e2bc538a3) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1e23b4758ad)) (.fork (leaf 0x16a2744a893) (leaf 0x141852))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xd5da4346)) (leaf 0x3e85f0bc1762c85509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 5 (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 6 5 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 64 [62, 56, 128] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(inc h 1 7 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(prev h 10 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ca354648c5)) (.fork (leaf 0x105163) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1f23dc738d7)) (.fork (leaf 0x17a2744d895) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xf61ac2d83b) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x1de3ac678cb)) (leaf 0x1622bc5388f)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1e636c69893)) (.fork (leaf 0x10a16f) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1422741081d)) (.fork (leaf 0x1662ac51883) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1d239454869)) (.fork (leaf 0x14224447889) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xced96242)) (leaf 0x1f22e45b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1d636c6584b)) (.fork (leaf 0x1d61bc3582b) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x79072)) (.fork (leaf 0x1be27c4b88f) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x19226444809) (leaf 0x12964b276))) (.fork (.fork (leaf 0xc214427849) (leaf 0xbfd782ee)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1c23646b8d5)) (.fork (leaf 0xf21d439835) (leaf 0x1348b8))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1fe3bc738af)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xdcdb224a)) (leaf 0x1822fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(bitC h 48 0 2 (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 8 6 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(prev h 4 4 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 12 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xe619c31843) (leaf 0x128820))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1f23d4728d5)) (.fork (leaf 0x17627c4d88b) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xfe1ec3986b) (leaf 0x11762744c))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1ee3cc5b8b3)) (leaf 0x17a2b45282d)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1e6354698c3)) (.fork (leaf 0x1de1bc3384f) (leaf 0x130830))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x13e25c0f817)) (.fork (leaf 0x1822844e891) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1d239c728a9)) (.fork (leaf 0x19e27c4888f) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xcad8e240)) (leaf 0x16e29c4b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1d63346588b)) (.fork (leaf 0xf61b435863) (leaf 0x12c828))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x2023c470881)) (.fork (leaf 0x1be2844f88f) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x2023846c8a1)) (.fork (leaf 0x18622c41803) (leaf 0x125e44274))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xbbd702de)) (leaf 0x1622bc48831)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x1ae34c63857)) (.fork (leaf 0x1e61ec39853) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1b235c2c857)) (.fork (leaf 0x1d22c454889) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1e23bc758af)) (.fork (leaf 0x16e2644b893) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xd9dac248)) (leaf 0x1fa2f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(inc h 7 5 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 3 3 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 11 7 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1ce1dc33863) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1ba2f45089d) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1fa3746a89d)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x11e635270))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xb2d5e2ba)) (leaf 0x3b85f0b015e2a84702e)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ba35462895)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x106e06262))) (.fork (.fork (leaf 0x10ca17) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x16625449883) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xd259d338)) (leaf 0x1762cc5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1de33c6584f)) (.fork (leaf 0xe21b43582d) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x12620c09803)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x12d653278))) (.fork (.fork (leaf 0xc214426811) (leaf 0xc357f2fc)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1f23646a8c9)) (.fork (leaf 0xee1cc33857) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xd212422809) (leaf 0x14227c4e89b)) (.fork (leaf 0x1d62ec578ab) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x1722844c889) (leaf 0x145683504))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xdfdb824c)) (leaf 0x17e2ec5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(prev h 0 6 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 9 6 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(prev h 5 4 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 13 5 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x19631461883)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1b634c6585b)) (.fork (leaf 0xfa1ec3985b) (leaf 0x13683c))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1de3ac578ab)) (leaf 0x17a2c4568a5)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1b6354698c3)) (.fork (leaf 0xde1ac2782f) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x7a0d40e815)) (.fork (leaf 0x1c22844f891) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x13e2444788b) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x120810)) (leaf 0x1722dc59837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1b6334658c3)) (.fork (leaf 0x102169) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x2023fc70881)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1be35c6789f)) (.fork (leaf 0x20220438841) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xb8d6a236)) (leaf 0x1622bc54831)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ee3646b857)) (.fork (leaf 0x1e61dc39863) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0xde1ac2784b)) (.fork (leaf 0x1ce2bc53827) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1aa2744c895) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0xd7da8248)) (leaf 0x17a2ec5a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 91 [92, 89, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 2 4 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(inc h 11 3 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1ce1bc34867) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x17a2844e895) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ba36c6689d)) (.fork (leaf 0x10317b) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xb0d5a2b2)) (leaf 0x15e2ac4782f)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1aa34c62895)) (.fork (leaf 0x1021c437851) (leaf 0x105603262))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x7e0dc17827)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1da3ac5586b)) (.fork (leaf 0x16224446889) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xd0d9a244)) (leaf 0x17e2f45d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1d61ac3182b) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x640a813024043084)) (.fork (leaf 0x1be27c4781f) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x19623445883) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x11e80c)) (leaf 0x1762dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1b235c6a859)) (.fork (leaf 0xf21dc39857) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xa212423809) (leaf 0x17a2d44e895)) (.fork (leaf 0x1d62b45588b) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x2023c4768b1)) (.fork (leaf 0x1722644b889) (leaf 0x144681286))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x12681c)) (leaf 0x1822fc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 0 2 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 9 3 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ca334628c3)) (.fork (leaf 0x2c4388390660c818c21022) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1b627c4d81b) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1ee39c6b8c7)) (leaf 0x1da2f45682d)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1b635c69893)) (.fork (leaf 0x10116f) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1c22844e821) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1d239c64869)) (.fork (leaf 0x19e2bc4788b) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0x121892)) (leaf 0x1f22e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1b633c6588b)) (.fork (leaf 0x1d61bc35863) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x7)) (.fork (leaf 0x13e26c4b88f) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1da3a4728a5)) (.fork (leaf 0x13224444809) (leaf 0x13b846))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xbdd742e6)) (leaf 0x16e2d459893)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1ee37c6b857)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x10de14426))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x2023c440871)) (.fork (leaf 0x1762bc568ab) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1de3ac738af)) (.fork (leaf 0x16e27c4b893) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xdbdb024a)) (leaf 0x17a2d45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 3 7 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 12 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1b232462889)) (.fork (leaf 0x1ce1bc33827) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x2023e47a8b9)) (.fork (leaf 0x17a2744a81d) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1021fc2f83f) (leaf 0x139842))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xb4d62234)) (leaf 0x3b85f0b015e2a85308e)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xf61d439863) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1722d41c835)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xbe1742d81b) (leaf 0xd45a1246)) (leaf 0x3e85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1de37c6784f)) (.fork (leaf 0xe21b42682d) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1322240c809)) (.fork (leaf 0x14227c4e899) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ee3bc73867)) (.fork (leaf 0x15a2744688b) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x11f80e)) (leaf 0x1141b3)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1b23544c859)) (.fork (leaf 0xee19c2b837) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1d62ec558a3) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x13e2744d88b) (leaf 0x146685508))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0xe0dba24c)) (leaf 0x17e2dc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(inc h 1 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 13] (by decide)),(inc h 10 3 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(pinD h 6 0 (by decide))⟩,(bitC h 24 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 13 7 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1021842e821) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1762744d88b) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1be36c6585b)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x11562326a))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1da3ac568ab)) (leaf 0x1da2b45588d)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xde1ac3384f) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1c22844f899) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x19a2b44e88d) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xc7d8830e)) (leaf 0x17a2d452835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1d633c668cb)) (.fork (leaf 0x1d21a433829) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1be36c6789f)) (.fork (leaf 0x2022043c871) (leaf 0x12363f272))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xb7d68236)) (leaf 0x1822c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1be3646b857)) (.fork (leaf 0xf61dc39853) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xa213c2684b)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13d673282))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x124818)) (leaf 0x1822f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 86 [85, 70, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(prev h 6 6 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(inc h 2 2 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1ca35462845)) (.fork (leaf 0x10c163) (leaf 0x129822))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x2f43e83f07c0f61c83505a) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1ea3cc6a8d3)) (leaf 0x15e2ac5388f)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ea3646a8d3)) (.fork (leaf 0x1021c43786d) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x7a0d416825)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1da3ac658ab)) (.fork (leaf 0x1a224447889) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x122814)) (leaf 0x1f22e45a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ba3346284d)) (.fork (leaf 0x1d61ec35863) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x610a212422843084)) (.fork (leaf 0x1be2fc4f897) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x11e23445883) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xc0d7a2f2)) (leaf 0x1e62d459893)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1ea1d439835) (leaf 0x110619268))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1d62ec568ab) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1de39c5786f)) (.fork (leaf 0x13225c4a889) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x10815d) (leaf 0xdd5b324a)) (leaf 0x1822fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(bitC h 48 0 5 (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 45, 125] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 4 6 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(bitC h 45 0 3 (by decide)),(inc h 12 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ca324628c3)) (.fork (leaf 0xe61ac31843) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xfe1ec3983b) (leaf 0x11862926c))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1ea3946a8c5)) (leaf 0x1da2f45688d)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1b635c698c3)) (.fork (leaf 0x1de1bc2782f) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x14227448821) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1e23a473869)) (.fork (leaf 0x19e27c4788b) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xcbd9031e)) (leaf 0x3d85f0b816e2c853096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1d633c658c3)) (.fork (leaf 0x1d61ec3686b) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x5)) (.fork (leaf 0x1be2fc5089f) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x10b127) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x18624c41803) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xbcd722e2)) (leaf 0x1762dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x1be35c63857)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x10d613424))) (.fork (.fork (leaf 0xce12423843) (leaf 0xee1cc33863)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x16e27c4c897) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x12589a)) (leaf 0x1822f45a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 86 [94, 70, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(prev h 7 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 5 (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 3 5 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1b232463889)) (.fork (leaf 0x1ce19c31827) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ee39c5b877)) (.fork (leaf 0x17a2744a88d) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1021fc3d83f) (leaf 0x11f637270))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x11a804)) (leaf 0x3b85f0b015e2a85302e)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xee1d439863) (leaf 0x10760740c))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1622b41882d)) (.fork (leaf 0x1131a5) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1a625c49883) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x123816)) (leaf 0x1762ac4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1be33c6384f)) (.fork (leaf 0xda1ac2682d) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x18620c21803)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1d239c638a7)) (.fork (leaf 0x15a2444688b) (leaf 0x13d84a))) (.fork (.fork (leaf 0xe214426811) (leaf 0xc4581300)) (leaf 0x3643c85b0b416628849032)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1f23646a899)) (.fork (leaf 0xee1cc2b837) (leaf 0x1358ba))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1d62bc5588b) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1ee3cc59873)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x145e84506))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xe05b924c)) (leaf 0x17e2ec5783f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(prev h 5 6 (by decide))⟩,(low h 89 [90, 91, 81, 73, 121, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 13 6 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1a631c61883)) (.fork (leaf 0xd619c31843) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1ea3cc72875)) (.fork (leaf 0x17627c4d893) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1b632c4d85b)) (.fork (leaf 0xfa1ec3583b) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1ea3cc5a8b3)) (leaf 0x1da2c45682d)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1b635469893)) (.fork (leaf 0xfe1bc3384f) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1c22844e899) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0x1f23a4738e5)) (.fork (leaf 0x19e2444788b) (leaf 0x133e604be))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xc9d8c240)) (leaf 0x16e2cc4b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1d636c668cb)) (.fork (leaf 0xf61bc3686b) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x2023f460881)) (.fork (leaf 0x14227c4b88f) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x116a2b)) (.fork (leaf 0x12622c41803) (leaf 0x125643274))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xb9d6c236)) (leaf 0x1822c457831)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1be35c698c7)) (.fork (leaf 0xf61cc31853) (leaf 0x10c611266))) (.fork (.fork (leaf 0x109145) (leaf 0xee1cc2b853)) (.fork (leaf 0x1622a452889) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1da394668ad)) (.fork (leaf 0x1aa2744a815) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xd8daa248)) (leaf 0x17a2ec5689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(inc h 7 3 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 2 6 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 11 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ce33c638c3)) (.fork (leaf 0xde19c31827) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ba2844e88d) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1c23746a89d)) (.fork (leaf 0x10817b) (leaf 0x1388c0))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xb1d5c2b6)) (leaf 0x3b85f0af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x1021c436851) (leaf 0x105e04406))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x620bc1682b)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1de3ac5586b)) (.fork (leaf 0x16228448889) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xd1d9c244)) (leaf 0x17a2ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x19e32c6384f)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x15626c45883) (leaf 0x12c651278))) (.fork (.fork (leaf 0xe214426849) (leaf 0xc2d7e23c)) (leaf 0x1e62dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1c23646a899)) (.fork (leaf 0xf21dc2b837) (leaf 0x11161b434))) (.fork (.fork (leaf 0xa212422809) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1d62bc558a3) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x1422644a889) (leaf 0x144e82502))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xdf5b724c)) (leaf 0x17e2ec5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 0 4 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 9 5 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 5 3 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 13 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ca31461845)) (.fork (leaf 0x101163) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1c23746d8d5)) (.fork (leaf 0xf61cc3583b) (leaf 0x13783e))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1da3ac668cb)) (leaf 0x17e2c4578ab)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1e635c69893)) (.fork (leaf 0x10716f) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x13e26c0f81b)) (.fork (leaf 0x16629451883) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1e23a4728c9)) (.fork (leaf 0x15e27c4780f) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xcdd94242)) (leaf 0x1822e45b8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1d636c658c3)) (.fork (leaf 0x1d61ec3786b) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x5d03a)) (.fork (leaf 0x13e26c4781f) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1da394628a5)) (.fork (leaf 0x19224444809) (leaf 0x128649276))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x11d88a)) (leaf 0x1762d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1ee35c4b857)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x10e615428))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x2023f44087d)) (.fork (leaf 0x1d62bc568ab) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xdc5b124a)) (leaf 0x1fa2f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(bitC h 48 0 0 (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 87 [88, 85, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 8 4 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 12 5 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1d236464889)) (.fork (leaf 0xe21a433829) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x2023f47a8bd)) (.fork (leaf 0x1ba2744681d) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x2022043f861) (leaf 0x12163b272))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xb5d64234)) (leaf 0x1822c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1e61ec3a873) (leaf 0x10960b414))) (.fork (.fork (leaf 0xc611421803) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x16a2644a893) (leaf 0x13be70280))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0xd55a3246)) (leaf 0x3e85f0bc1762c84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1de33c4784f)) (.fork (leaf 0x1da1b42682d) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x19222424809)) (.fork (leaf 0x1822844f89d) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ee39c53867)) (.fork (leaf 0x13a2344580d) (leaf 0x13065927a))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xc658523e)) (leaf 0x17a2d459835)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1be3746d85b)) (.fork (leaf 0x106a0b) (leaf 0x11462126a))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1de39c578a7)) (.fork (leaf 0x1d62ec5582b) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1448d8))) (.fork (.fork (leaf 0x10aa13) (leaf 0x12781e)) (leaf 0x1fe2fc5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(inc h 1 5 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(inc h 10 5 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 6 3 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(pinD h 14 0 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x9a2212c72f16061cc2211c8251416258a1f2c3e514c110264508246880f0d4c562834e880b0a042834403854a09c2200c4db14c50bee18082fb047d0ff6531876507f728444fe43ed8d8a1cba1f4c2550d521b8c35243e7881a13d426b43cb91ca0f2a1c5c925123e29ba1c4c389071608fa1f2c213117a0f2e474824c878f1b1435243bd8e722bfc39943bb820e042412543a989ee024c112439b943a284426f439189ee135a1c6c82306f726444b2437989ae0dde1c28383047d084e53088b9042622f21bac35906be092a1b9ceef1dfd0b461688d4686e30b446a2436f85a2350a1b6c2d11a810dae1688d3e852b0a5462f4369852a31721b3c29518b50d9614a8c5886c70a5462b429b853631421a2c29b189d0d0e14d8c4c86830a6c625433b85363122157c2af18650c8e1578c3086430abc6174319855e30b218ac2af18550c3e0058c2286170b0c5e8430985862f3a182c2c317990c0e1618bca85f30ac45d742bb85762e7a17bc2bb17390af615e8b90858b0af45c742ad97020b141568b7285eb0b145b742f394b21ad2178ca5d0bc50b2e52b82ca82a3296c0a8407f94ae01fa177c381047d0bb624682eb8d7e1cda174c48705ca0d2a16ec6890d1629ba16bc2530b8e223c2dd42d39ab60b9c6ae42d19a76000469e42bf864e015419742b7974e2ea415ac5cf14c10abe613825518510a6e62286cb188d0a5e61a8aa9186d05f6630817d18c50a56629825f18a904fe60a8c1315462faa079c0f317fd002e0058c0f17fe0a3c00582c10586303c09f8bc117a22f8c00582c30562303c09f8c1117ee2fe45f58bdf179e0b445df428f97aa2a7c5eb413f97fe2edc5498bb880170b4c09f82c317a60b045e282bf176a0aec5d28297052a0a6c15782b5051e002c77e8efb1669002e0058b42851f0a3c5a842b5856a2d6a157c2af16d10a6e14d8b78852b0a545c44297856e2e5a09fc2c305820ac415d82bd17ce2fa45eb8bd117822f0c5dc8bb1173e2e4416b82ad052e2dc45b98b6d16c204fc5af42d79702196c5be42d385860b041588bfb17fa2fac1678be317a22f0c168cbaf174e2a345d442cf97d62f5454c8bd6858b0b145ae824f16bd0b1614b8b6085872f1c12c8bc885830ac415f8bb285630b0416182b1055a0a5c5c18b8516fa2dc45b98b6d16c204dc5af42c3857a2e4a160c2bb17410afe15f82bd056e2e5215fc2bb17450af65c5800317190aee5cc825317350ade14a82b1170d0a5614d829516ed0a6e157829b16cd0abe15a82af16b10ad615a82b71df63be459942b780162d0215ac28f169d0ac614a82ad16e90a5614d829516c90a6e157829b16ad0abe15782b11df23bdc59842b180162cfa157c28f16990ab614a829716c50a5614d829516a90a6e14d82ad1dee3bd459742ad80162cf214dc28f16950a5e14a8b53052e0a6c7798ef116550a6e0058b38852f0a3c5a34295852a0a5c77a8ef316590a5e0058b3a852b2d24147ca5b1689002e52b8b3680130024570800a851b002456f800a8503002456e800a84f3002456d800a84d7002456a800a800f0024560800a800b001453f800684bf001453e800684b3001453d80068007001453c80068003000453b800284ab000453a800284a700045398002849f00045388002849b297452c8a6a8497296c52b8a68848f296452e8a66847f295c52d8a64847b002c5278008847728fc00542199476002a10bc83f000d085641e8006842720ec00341fb9072001a0fcc837000d07d641a800683e3203c00141ef9012000a0eec8050015072e3698006838b1b4400341c38d9e001a0d6c6cd000d066e351800283331a8400141978bea001a0cac5f1000d064e2f78006832317b4003418f8bd2001a0c4c5e7000d05ce2dc800282cf16d400141658b66000a0b1c5af000d05862d6800682bf16ac003415d8b52001a0adc5a5000d05662d1800682af168400341438ade000a09fc569000504de2b38002826b001c2b280048263001c2b18004825f001c2b08004825b001c2af80048257001c2ae80048253001c2ad8004824f000c2ac8000824b000c2aa80008247000c2a98000823b000c2a88000822f000c2a78000822300242a6800a821f00242a5800a821b00242a4800a821700242a3800a820700242a2800a81ff14ec00440fd8a72002207dc535001103e6280800881ef12c400440f5895e0022077c4ab001103b6253800881d3102400440e7880a0022072c2f50009038e179800481c30bc400240d985de001206ac2ed0009032e1758004818f0ba400240ab858a0002054c2c30001029e1608000814b0afc00040a3857a0002050c2bb0001027e0b28004813b0584002409b82be001204cc15d000902160ad800480fb05640024077825e0002038c12b000101be094800080db02ac002406b814e0012033c0a500090196050800480c7027c0024061813a001202fc09b0009017604c800480b701c4000405980de000202bc06700090156031800480a70184002404f80ba0012016c05b000900ae02c8004805300b4000402780520002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0xb16162836506820c6461d42c582fa319a15bc3030b6e0adc17b82c505ea176234ec6ad0eca199a163ce271c4a24a453040cb80020cbc15f80cb058d0de653184f306f1060e53184f706f104ce12a8183029204ca2f8cdfd1bfe15a42f845f9800220bc40945c194c2172c47788bc8b77094c2e085ba851b0a34521407384a601e403945b3800216ca047c253015e023c03945ad84a617e42d645af849e16ba262c25509891a6e129809300e5155e12980728a73155c5314537931a263c29c85368d3309ac477895488cf094c23344938012124a1c3ca63070e0e4234bc27d04e10f1e12a83c687cf0f9c53146958c8a2bb4325469392262bec48d41a583462a9c0d240ad84b202b226fc4df14c5135e26b8a628d23001c403468d8002204a13cc27913d914ce14685328bef09642fb468b917629820a8c6cb02a11a2600082c685e3025c1784687917a2982338c2550265102e135840a8cdb094c039466b849e00ba0b4c25f02d112ce13c84b280d3000c034466784aa1a9215cc007057119961468a428cc727fc531466180122922318c9fb14c514f65008a6289b327f4531432189b2298a182c2530b750af6004853c816f0c8405b8c1d18261a0c60a428f97aa186c5eb40b78c620c145ff828f060a2ffc31880b7057a2fc45ec83030b6e0adc17b82c50bb20bd45b58a8316d90a3e5f58bef051e0af205bcbd5016e2f5a32fc29f04e51976493860b12250c461888317047d196e5318a2d0eda159a03fc2b500fd1946649874519290bae39e82ea8c9f0ef40d687410499193647788f714dd18de4ed89b28bb317645bf4305860a301a2dec5bd1d8518ce2de8ec08c630c1460442b7856e2eaa2dbc5b7177518be0bb817f05dd18b601e8057065118ae04a82ab0449189e41288c08c4b3a744ee8e9e8c4736b41b08dae8c4333843ce8ce28c1b37f44758dfe81b30c9c06c83288c071d4c0f5824d000a092a2facd210546347a2f9cced19de33846718cd5157a33322f8c8f114dd17be494892305fe0c9a2f6c32f15020caa2f5c0cd0a4209ca2f4c38b122d179e27d82248bc705ec13d826e8bbf122c0b8846e8ae71b8c3758246861f09fc134430984fe09a217cc4d714c50b3e364872e858705ec13442c1827a0a140d042b18b3a167c1a842af8df61bf4123429b849e15ca14bc6f70dde091a14ac88f1116091a079c915164a2442005c2970bbe0a5414d82bb18860abc18482f900160ac416082c31846304c6128bd5059e03cc5eb8c150c422ea2079cbaf178603cc5eb8c150c9a2ee2079cbd1177e2f3c5f28bf701e6302a17cc2f917be0c3c09f8bf286130c3c09f830917ee30340058c248bbf05f4636429798fe31f42ef829718dd177e15d8c3f068a0da4191c17d18d50aee19185df060a303415d830917f1177e6108305180e2ffc60f8c15154a304a182c2bb17ea2fcc16782bd855a2f6a15dc2ad05f22f82156c3050bbe178c15d82bd0bb20ab22f1c2b71759177e2db8bbc8bb32df42cf8b7a8bab34b40038d2e8ba735a40028d6a8b9f38c41fc8e328b7f3a4c23f8e948b7b3afc2738ebc8b733b7c1468ee086173b9c0048ee886130be45f2830b0b6e0b045e042f9861216e415b82f88b732efc2dbcbb7012e2ee22daca63141a1d744ff45b385be0c44163450194c622342ab43df87be140432345b1939226e22d7c5fb0af615ca2d6c8950b8a16ea2d5c6cb012e1e4c11245a98ab6169e2fc85fb048d16964e389b88b470fb412345a183f207d4530858f164e22fa2ccc967162e25a22c7c8b714c106b639781ad0e6515c623f82be8adf13ec2a0856d8a7e15ae046824a8a83051c2a045699bfa37fc47c8a608acf298c4fd8b2713fd0bbe1be82ee8acb26d458589bc8ac7137453145618c2e157e3f9866e81ab0e7406a83a28abb05ec23b81a289cf283c2738a628ab719cc0c785598cfa09322abca0b1401032e065824a88e311c423a8a6c853329b414c8231045115560b8813b03a6069a2a9c233027608222a8c14d0449153e05c80bd047d153620c8417047d152e1fc83548a9329844128923111a282c2a1454794c222f458b88be831f19cc0c7866e8a8b0dd41944543917229822a0c233045514fe1128229013214ee11a824a8a731a4c34a8a6e8a6f264c4c7898d13220934346868f14dd14d673989951ce914c61e5839f0a5f23d447d824c8a570dd41a9452784062a2c1034525854a14760b682708a331c3c0d28ab1033d145627b84e08a271a6434d8a6e8a1f0214125440991461022283cec509fa3b1a282c6c5048d140e39b8ae70e6914062e58a6089ff326465644f999c208e467144e98cfe1a0425044db8c56188c24b8ae90cf113364608a60898f260c58c8986898b1aac35242ed89160bb20c9c189032619d225ccea704f23aa225ace731cea266c4ce824c88531f3c21444b19ba23792257ce3d04d638fa256c9e1137d12a676484a88957103426b445388a63b4a254c4531da1129e4c7898d14dd12865138a1f14dd127e3f9880304cd126e33a8ae70ced125e311862b0ce9124e51387f91491119e2fc85ba88cb1abc126445d8ebe1a9222bc73f0e8629ba229cecd05023b3a225c59d088911263ba8773048d111e31386330ce911163f985fd0cdd11063b8876f048d10be3e785fd0c8510b637389ba88571b7c4df44298fc2)) (q (ReplayFast.packedGroup 6 0x218e530882710c317342a1485f95da133242ec24d0b26156a42dc67b0bae19d2233c5db08cd216633f87d70c950b861708688907f24d45304087806e19aa03ac08700e907ee0fd8980902b0ec453642c5853a20fa156c8150d1904fe156813f0589215e6db88559b1a3682429cc9303b63252428cdfd077237fa0e5c6bf130e072c39b484f9cae399a0adc2cf0d92056a426cc930ea63252425ccb9198114be6fe852f1bfd06460c881890d0d065626681950a85071641289c70389212640c868c908f0224056484599261d2c64a48438d92276c167815b82b61cda3cdc09707391e663cc879a894b020c252479b8f3629ba336cdf51c1501d603a866c908335244088d4a907f061c133483d93b60b3a41dc7890daa114c36c832309520da241cc9df0cc120de6608cd48b03160412345c38b860c120e2c963038a25aa136c267156209b22bcc579053520d633c8af10ce516162c2867d0c910f7e4e383de906729844128a1b0a85207e240846e902717343ed8642900f1be418747b98f9e201a2e4c67b0b92191a1efc7ab0f7102fe1ee867b07bd02ee05d80bf047d20464138a60901f248449684a6901b11dc01f83269017089c55582289013091c3f3829a8f931f24403c6db0f8520160c5818d05dd200e53184f705f11fde50584e70ac51fd64f282ce8fe315f414d47eb846605143d247e78de21bb412347e382ee08fa3f0c5370f56160c34a47d5812e025433747cd853a09ca3e0c5810535052e09c814b0ce10e061c080bb0aad1efe37989e113651b8611a808d044d131637084c48f7b172c33d86468f77185c49385cb0cf61f3c32347b992d625a441087b78d6209323d8c81b0d191eb627b84fd0c611eae4c8899304991ea60eb87a7807a06923d2c22b152a08b23d1c6e7139226fa2fcc81d0bf11e860a486708f3f1054209823e8f3b074c0eb824a8f27219c43489628aaf024c03c85568f1f0a1409c81a08f1b298c50584d88f1724a453046eb9c1a37c46ea8ddc8da7298449185428b6f39dc2db46d19caa39a2367ce551cc90db67258e2906d91b367018e148d7b37646f946b99bb237b235bcdb31b910b4e1698d9c8d6b36246ce45d59b12368a2e9c5d50ba51aa66738cfa8d4b339c68046a386c63342350ccbd19a11a7e65e8cd686770cec656402f805e322a301cc73191517d60178c848bcb31cc64245bf8b7a1b4c70b45bd86d61b44702436b86d61b3c6f7436b86d61b346ed436b86821af46e5434185ee1ae46da42f785a617d46cf42d385a60bdc1a0836b1aa10b4e1698d8a85ef16e417b86b51a2516e62dc86a919f916e629686a519d114b61b186a319a50d8e1b186a1197d0d8e19d869f195d0a6627284e305310cee0be8363193505f6017833b190d00be18a817d18e9003e007800d049e012c17d802e8a531d2c0f1860288bb1bb412a86c50d5a11721ffc94f0bc90ace4f486b681070acc04140d787fe035a040c3ff01011276296849c82a714b40a942cd8a520b32156c2ad0dd50b161568c03058a16fc60d4315855a0c542dc8c04897312e42de46d78dae16f236ec4b90db91e2636b86dc8f0b39bc74147719ce23a023b0ce6f1d011d767288e608e87394472f473f9c420dc239ecdfb1c211ce66fc8e108e5337ec70747279bf2383a392cdd11bcd1c766d48dbe8e3736ac6df47199b56370238bc3671b290b4668382d08e233424168470f99be33c2385ccdd19e11c1e66f8cf28e0332d466446ff996e332a005c00b194d1bd60058ca48dd7300c18a42ad8dd60ab45ee46eb97b22fc2185ced706150da676a830a868b3b5c76d43239daa3b6a05bc0b7191d0bd605b8c8c801702dc0058c9085770bd463b40b78dd60c8c1b48345016e0aec62046eb85ea31ea374c2f518f10c2e76c830a88a73b2c22945bd9d7616f236eceb90b7918ce75b86328db33ad431944b99d2212e236bce8f0971176674685d88dab3a2c2ec45b79d1216da2e7ce870b6d0dc6717837086df38b41b744af9c5612bc2e78e36895f12bc72146d39c021b466f586cf9bae1b366e386bd9b621ae66cd85f585a6361a1b3cd5706cd0d966aa83648687354c1a145d39a9e0d02169c36b0bea174c6a682d31abd174e2e98d6c8beb35e46bd42d19a360b4218ccd1706310c0e68a83028bab344417b436b8d6a0dac2ea8d0f0bea348a2eac5d51a611ad667c86a999ca1a9666786a399761a86655869f992e0d8e641833b82fa31c218acc19058905f62df817d06c60cec61c8c17062905f60be8c648b7f30042dccbd917d90ade5b682b686e72dac15b430b86e60c2c2dc8ee486170c2c776437386e616fc2dc8ee28b7f0c2c77544b989723a942df8e9a897312e475745d98bb23a8c2df8e988bb312e475645b78b6e3a842df8e968b6f12e4755437186e2173c71d4371895e391a1b7c36f0b9e38e21b7c4af1c890db61b685cf1c690db62578e4086cf0d9c1b682d31acd0db62e98d7486cf35e46c1436586ca0d9c1698d6486cf174c6b943659af236021a1c34306ca0b4c6b143658ba635c21a1cd791afd0d061a0834305a635821a1c5d31add0d066bc8d7c85a30b441a085f51a550d062ea8d3886330dc418c85f51a510c662ea8d3686070dbc18185f51a4d0c0e2ea8d3485ef0db417b85f51a490bde2ea8d3285eb0bd41b380b7187a0d0a17ac17d18d1) (q (ReplayFast.packedGroup 6 0x1c1c6708ce319b22af46664a839246223448e4a8184fa09ca53fc011002e0bbc16f83ef073929f61fc82df0739285653184d9162614f23aecbff051e04fa3a1c4a714de28544b2437186e21d721a1c3710e850c0e181834285eb0bd465048e9816e328a3aec8e90eb929ee4748e5c8b7f12bc7018e1a86cf0db442082b706e616fa1b2c36510820d9c6cb4a5186ca364a475c3651b2112be25788ea86df387c1b74751819e29423a6ca610a5e1d443a685f0891b101c24649e7898e261c4c189e705ce0d2a358c12b0d61205e414881694f3048c08b89a894ef204434641858bfa061253ac52304fa03040c387cc91ab0fbc1fc8a708cbb0dfc32e40b182562352025c0b10095201e3798806829705ac0a549fd94c6282c4fe43e9824e0fa2539c8a10f6123364668a6090f702f443d45f9911617e2165c8110595180e374860294e3249c2ff891694d728ac29e4a6981de29b2533c40f082208fa532c76309b1297e70e836e94bb16743974a5b93b606b252cc04d0cd5295e23e853294ab091c14b86c30eb22932529ca0b0a792946068823e949f030407846b18f561ac44b24a4d8d5a199a2bfc5950bf61fc42bf83268bf716542fd488583f60932418c885106227b2525ca630a42158a524c27d0409291e1f48246948b15d414d43f387e60f5a521c24705460a7c14e8595052e06b42d443e9824a04743ac83e894830314064823e858f0b1c3a14a3f82fa0cec27f8853190128f64938916947701740308204947322e42a54a319c0e28be4758e19095d022601080190a7602244054a2980ce01b4102406580ca01ac1024a238c8e2b8c3244a218fde1f0a50ec76b0ed2091a1ddc021003e006429d83ba941f27a4489892714c127fe4a3891093f7285c3324817902e1a324f6c81d0d1927ae6d68acd1b5d1b36366836c93d3224453049df94c60c8456784de93bb251c33749c38df626ca4dcc947136f249c48e49b183522a140d34897912e24424d6c17502f208fa4d4c9db134f0a5c4d9465d94c2224432e49a581ca092a4d1ccd519d5268648d8af712210ed650883b491370ed45304847941a25aa1ddc3bb108d14ee119853a912f225c44d8246933f09bc54b8266933b1eac4c3435186a22b0c1a7499b945614e245bc88d116d266611f854f0cd5265e446897f924e244a2a8c4fb0aa125ee09c81aa83d309fc0d141e583ca07a4536496d87c229b24b3c78b0c5b0364316824a92c323a472d495f82ee253230fc5cb0499187630f861d048d1b4e15a86d292bb171440e824687430e8c56183a092ab069c029850e92a70b9c172895193122bfc4c1494f9416252a2ddca61032216ea4a6c477126d12361a78353091a0b9c4c0494b92ca2bf44b549418eda28b4501493f91f61eac49ec0030766092a49bc03f0341151617f8544926b298440e8a0b099924ae07080e50bd92496418868c924308ac5478226921f28ac501490d851204e4029490b945a18c2484c39114c5241e6498c9503c607ac125490387ee02541ce45598cf61562480c1a10136068a47ec67315de19da47cc59d0ce51f263f987c891e70a8c14f867491df180432347c1806e05e40d046e58c261b942cb87c091db0c94564832c90bf251c30b89109077097c126473f94c2217c34546258c4a20ea36bc6250dad0b1e163873e86db3924163836c8b6f18942db45cf8c4a173a257c2c7095d1ba61b986e88ba721042e9434390820d0a1b2c84106c91c5e420871685eb0dcc17a42bb86e60aea017c2b706e600ba05bc373016d0bde1b98841056e0bda169c2b706e6210416946a386e60adc351452d86e60adc296436b856e21041b9836a86830adc1b98841068237222fac2b706e617d22dcc373056e16e219dc373056e0cea0bec373056e05f218ac373056e0c5209fc373056e04fa1b1c373056e0d8c66b470180161c0237fc00b0dfd1e2631287888973189425c46dd8c4a1b722ecc6250bb11b5631286d48ebb39243ae47439c921d0a1b7c2c706dd0dc61638e2306e123ae7248e4c91d33924727414d829a19c2473c29f0d2d0b8e11f82ef05c60e720c2c7cb119d014e0d08053034d06060c08185047d238e1378aa104e117ee2fd86f70535236e5308247112620642a1418b8316063411f48d989f233b246bc9c1138a29ba46ac12d0b22156a469c24d0f5620ac4c248d184fe05ec0d048cf8fe61bcc3e14849905e2122466c68b162a1a1a449c893112a091a430c3ad01c2092a1dac92710c10eb61d683b514d9137653184f709b91a0e60a86831825232e3d584c6918b1eac4b448c1903a25b245fc187117b0a7413748bb9046093245cc35b06ba29b216dc37505b60d52413c827056a150a45bc923122515de2c58577053522d603d82350411229e22986d90952229a459c3f9128e0d2a457c9c7137922a6173854a8deb282c40e896280170dcc37a800b10a63202005c2f500150dce61a813d186d0ade1b98041056d229e76e830a860b18442ed8304913f02cc0bc804a913b05ec444c48708dd21fe3288c6e90f705e40194031808600c43354875848e0a5c30a487387f2250c1d346158c2a165414d487190521a320fdc1fb130d030e06180c1122521be17283ef074d21ae3088615048d0fa612386c707d1012e0258033806619aa434c67502b219ba322caeb0c89219e33f868114dd) (ReplayFast.packedGroup 6 0xdce1b9839d043619c2312c2550d8a23a43a845bd88e612242de8624954709dc148826e8caf194c2ac865714b529a61d6824a947f37f41d78dfe91d3260417386889137207444d4841806e19ac19e832a8fe3166c55146d98db212a2312ca9d065d039e193832b01ce29a22dec489117112be441894314e10dce3448b09047d0a3e654828f147d0db63f88ca9051e12ba1b3c7f1051e32a41b342b78fe20a3c65488e906da210415b83730b7a3852283c5070c491ade3f886b68e4b1fc439244b18fe212c2017c28f005d0b4e1478ca905a51a8e1478ca90d4514b61478ca90a590dae3f88ca9051e23a41b545f5851e17d22dcc28f195216e219dc28f19520cea09fc28f027d13fe65484fe86c732a414783628e0332a4380400b9952002c65a8cca88a7141c22944a98a0e12a25c0c7f11b992dfe6548cb296fb32a46584b7b8fe2373a5bcc6cb0e6d2dde4ed89c70de626fa5bac6f3138e12b25b9c77516e30abc4df4833926220ca58dc6bf13262c6a5b7c9270c16244a007c037001d2db641f832696d7249c109480d8c161f0a1a0c3dd10190bde65487f1051e0bdc35b87810681229e28386dd114d2da609d89b1013e081a5b3c00714d92d962c88753162d2d8e09e896496c316644b2847f102217b25afc47f034524de23f89c9126d2d76531888d0f192d464a38914946f01b451b4b458b3a278439946a58d4a0c0a592c6cb0e5d29965318a0d14c92b965638324946f0fe44a1839e91b3276c4df42bd87ea0af23c0c9eb1b311bfe6548cb30dfd17ce66d85f28ef71f9c3f987c28eef191c572864a86f713cc51b8aa483eb333466c88d8833300f42a24165968a07d40cc816516490ace4b08e6a83330acc0cc89db03f50ace0fa8b45164a276c0fd86c903ea2d4415942f380820c9a159c13506f62d3c09e878105e61ddc159877a96b71e0c5a546378de618da5acc99112d51f8e0bf87e296a32d445a281f50e7d2d5e35485d296ab0a7c520826c96a708fc2a783770d352d464468a60969f26444a54a95874a2a541d34b4d85be0d2a5a5ccb909f233044d14b49853e03341364b47853e05ec13f80b30a3e09ca5a2c1f9042e25425a1c523159922d614288b49683252441c4b3f87ee014459ec48b05fe0d2a59dc48b06260d2a0bec28f17fe1a0c0be422d8a7608b218ac28f062908566618cd5121d07d60fa821512a12ce614a869295e702545794b3791d6369259ac23f1667024c1ce4b31938e25aa121c375048622e2592ca610b1e2c9434543158d060c52266ca61124613323e6c1870f992576530873f12ba151a597c6fb0ccd2c6e4c28b1b130d2cb613d82c2965719243238a2300820a240d04a9d87b22a7241dc3b311ea20ea593c039005a067a591c2e509f6240a590c30319d633fa1b0c361134e228c4328a60963f01dc1124b1d90d627fa58cc27b04e12206440863094ef0a7c47143b5876a29824d0ca610b9a2682257c8e9095e0dcc42082b70b7a386a181c8e906050d9e47483668ba723a42e9431991d20c62388c8e90e210b4647482d085ef23a417b42d391d20b4a1a0c8e9068126e65168aa493432984508854286c315944a388a1134217fc48e878b105e0d82440cb0f0a7921962ff89b886c3167423f89e1110229dc34688650b3a278444082fd06c20cba41dc83b04952c5e37987f30e652c5616a86889627021403e81a6962300e40f581e8858b147c1624b0d86ee10024d3c9e1134d2c2e4488a6090e70fe4439806313492c2602c805b0739018e1d3806307392c1e13d87cc87f7298c44683fa960b00fc4684ab3824e04942ce8ab296070e14048807295ff18346f4484b99da17cc310884a952f1e2c1ee8913111a2982303c5950c0d22fe35f87470e6d0b1645f8a9705892bf62ce87f30359243e27c8cea8a67139429947978ff61b243cb47d19416243a3e2c7c50fa229ba57cc78b1246203230fc61f14c11f263b187c895ef01ec0784af5853e08a404c82248c3f187c1f243bb80f60eea54fc5951521239653088e5153d2bce14f822495df08dc1188a6c95db005c008837695d7248c3494ae78d96089a571c6f904f62a1a3b2c7650ece091a570c49100a20d2a56fc3e312d92b76363866681bb037c06e832c95b7276c22889ba95ab08d403d8a4895a7298c550863095a31e94119856c951f2a3c57187bc8e1f02541f8839c8d331c3c531468f8d1e1a62474cd0d0512342a05bc8e9016e2ae464440b7816e328255ccc93192a2ae464047f19b8a370c4488a608c0f181c3f84acd84f603340bd865e95930b641d380e506a505ce0b9819b048d2b164ed89c7137d012e0bf804a8c1f183c3098246947701945148a3b01592b0e4de8b0713652b066378603193a327c4298c810bc92afe060827f04d125fe14a897e957b27a44bf8a608cc328cc330481990320a54346447388e6207a55dc13b03c6069a55ac61b08122442559c2970e5d2ac62ce8a90955f381c704860d1bd21ae2556c27d0a9e09a2554c9db08492a9636489db13012a8e020829a954322345304a9f90461cfa2d7c1230b5d2a761ed8a6c953309f406082689527224c4f64a918ff60b3a547c5cb0cf6192245dca0b0f5623144a786af1175103e20784110ea11c3e446870e8b5f15cc2d74a8d93922a2e4ed842a950f09a454d826e8e1f282c50a47078e1e)))) (q (q (ReplayFast.packedGroup 6 0x249c23f85710a660cbc193891d066a22e4020893b129221cc14084e316d2235c2e6885891e70cbc542832c91d3271446b84a7144a261a46cc9db0df226ca2dcc5b90ba522160e58884907328cc41c4871904a282c0ca485d9ce6265473a45979bbe37c46ea8aae85070a0c0d1429b8c1e091c2cb829a87bf286c1ef485786fe0f7406083d68cbf0a2c1f185328b1b02cc13e865e8af316342bc42d385a6188c35b44ed89da138c26f483f8d6a1ada419c0c10c3627fa3e8c3dd064d1e6e1428a63126e282c29e89ed103a25c45b1466b8b3e19aa389c6e104951b0615b836b1bd21834366464f8fd615b230fca1f0a79160e22488ce855b160c33e8694843b20a41564165843a0592175c2eb049a1644327439186fe0e4213ac29304ea09ba2dec5590d2916ce1ba82590f5515fe3f687c288c30dfc55e40cb88c6117c06586010c162daa065c4610196265a246cb850919118622d845f070e117c0658461165a2dba233cb0108cd127e40e896a88e732042d944618c02032c22d845f1212283a1ecc9471231032e2de888d01950596233837282bb057432340cb819616f40b2845f165a282c4a041658196059422f846304f609a20b2c60b02ca2d742de888d10ca16f4065845b08a21184231845f13b6177c44686f316ee0d0442083d905de04e45c386cb124e282c5c787f317061cbc2e585910b2a0934224882310e10f6623085bd08be032c446816508c6116c29c8b7706820fbc244847307ae0f6c1ec8aef1686118c22f845b08c211442ef86f311b227044e284fd13b62e3c59587f309d219e4397809715cd059630585bd111a21940b2429981aa14fa0b2c5bd1416223437988d9138a2704360837f0b7a118422d845108be282c4fb84631112059424484730196187c1f784f70a2a0f5c1ec829907de118422d845108be177c2de8a0b13ee118c44481650de62b141a080cb111a276c24f8b8f0afe2cac3cd872e8d83280c493891d119e1f1c49d84a08533025414c461f88c2116c228845f0b7a118c44489db1636187a338cd991b0a188c42b46578dde1b0c5264625924e190a2deca6306fe16f218fc31f034916f622d845f09ae13dc53145b38bea19c22c3c3cb0b96151a26dc5d9114d058e2e688328197058c06584db15420dfc3c644db81960dfc531420d856a08220f9c7f30bc5032e0b186c11416032c4468a0281971b040b1820d0d8228ac22f845b0a2a138c27280cb13ea118c55185e304f6034406780c11416180422884610b7a07cc4e38825038a108c5a785870ab21c4c34a420d954227f20f9c5b307de16f411f8931104a04e45c381411342014c10640cb819a058c3608a0b10ba058c36088e90d8228b427e860102c61bcc12d80c10fe6117c46787cf04f61f44505845b08a2118423189db13ea122c28a883f16ea16745a2872f15761b2c2d586e10f4a189422584db03e6195c065483f84b6034406787f30b660fbc312823f0d960504486872f107e15b2474caa113f921765508a02907f167c564483190a2092c3f8cdfd076637fa3e8c8870fa11b0622d845f100519c627f887f051d18965c3875088cf04b409884c686e7216c42e433f9bfa37fc428893d0a5d0876095812f098d086e2e2846682c70f3c0b1419b904a150a0b1c1631542066c19f845f0bc60a8c13d848b01a2033c060848708b61144230846313b6086c19f845f0bc6033424381631416180422d846113b628ac58d883102ca18941b9421b8b660fbc11f81390ce21b2c39787370b3e16742c886710d96086c10e839d05ce26144c986c08aff15642ca857f0bf619e441f8575032209321b9c55913b60dcc2ee894311e50dce151824714861654578419b82c6066c37b88931416121c4d5870d0dbe0cfc22f85e304f60344067860108b61144230846306e6276c58d88310ab20a5c2ee894311e50dce2d983ef047e04e43388053162619341b9820d05ce2a4c3b2420d8c9a0dcc10d820d05b20e8c104806704951c364118b588d8319c436586010c9a0dcc0a08ac905ce26144c887ab0ab209642e5824b11d21c34029433f867e0332326c4fd09ee14e21dfc81d0a850cfe0b1833f1542276c0b1848b0de62e3c3f98773141618042288461077e0dfc29c8a27158a26fc2bf8341064e27144e08449008213a4549881d102e1a544be873f0f8e1cbc3268b90867f11840b184510c020cfc44686c0867f1bcc19f8b8d16ea1fc41954b918b220932360c9db02c6122c3798b8f0d820fbc23184610fe618042288ac506822cac397879b078a15fa3cdc77308922a4c40b82e712fa156429c867909ee1e6a595c7730b3e16442ca84491526205c1738559049a0d4c12c85cb06ea04ec4938b2a971f1fcc5058993035a0bb42ca81c3089220744b246c182c6121c505860108a211844ed8a2b1636059430fc8870de61dd43b98a0b106211242ca857f0d8220fc30f4b8d8ee611244178a928e971d2c3a9824c95d304c409785590cf22ba442d4b8b91ca2c6c30f8b898ab202c42c88af195e219e2522c94312391b061578a45048d131e3d58989098e20ac360824c970f04e43384b8584b20dd25b6c1590c92055c0af873282c7117c22d8b6c82b305640b1873297072cac109855896db298c1bf880296d709ec13448e98d2a01043bb8b6d0c8d195e41f8b2b16d6195a46dc93111b5) (ReplayFast.packedGroup 6 0x2692181cc9d16f90b8623f89ba85bb0bbc59a420f89c61382048c385012101ce09c814c8087276c02186f91365010e1078043087210ec21888d5091e120c5c382dd05fa01cc13d88e305220b9423f847d150a243429c89fd046e25d42cc813d0f06081c07c8a9506fa1d441e6826885bb249c349407385ba034403942dd85ca0bbc1708b3485af14a464a420f93b6083c37c89b2841f010c21d843104f62e1c16b837f0a420bf4170820e85af249c349420f8ea209a20dac385166506be2e38304833b36dc5c0408194c628443b384d880870204021836114c503ee01f81e88103010c07d808113b6067437c89b2833b298c4fe8775137a26cc3cd82ae8217186c45b40fd94c628b4220856681f703ec4ed88ae81f702044ed803f01f60bf43e8847f137903ee021808113b629e407d86f9136503ee5318e130c46361467b8d991d6231bc15d80b716fe1bfc742869913fa333427c88c30e161d741688ac10e2e2df438e8cc703ea340c18c88eb1b4a36ec5bd8725065a2e04338830319fe2d2c5ad80ef0f361bd2076c98f131a1fcc2ce8673031e039e16e87aa81bb018403683a08087010c4ed86f3136501ce18088408087010c040807313b6037437c89c71375037649180c3061d01ce4ed80730df226ca039c081007e010c4ed830f017201cc040804315320c3c30d80fb017a267c07e84f7052203b409e813b02722ab41bb800105be083c3fb83a700c60dd42f688f301ba2d8423f847d08f62b6c3c5893f01ce0a5c2a384e30b8e2922076c081050a276c49b89bc81cf22e4073404393b622bc040803f050a276c021816d01da20cc4de827108fe0672076c081007e14844ed80ed00862a24040816d10f6042c267837702721e82085c043151205b42908081050a13dc14e82710c3603ec0d782bf027604e42a782df021506760da81a28217018c29540fb87f20ce448b878b11e5010e29089db008617e44d986ef1639010e040803f13b6010c1c28383135a01cc0218385070626b425e8acf010200fc28680fb050a1d6c09e813b02720ddc2a7899900622104138833d08fe11ec14888f30b320f844ca8aef14da10141d88a6881bf18144bf407385f626f423f878e8087276c02186f91365010e040803f0a42276c076808109ee143407d80df0d12042c09d81390a9e1a5c14880730085042e040828513b624dc4de40ed866626f4349847f0f160c92039c09300e5010e2a7803f133208fc1a48043067a0d1c42083a700c623cc23d824b07c22052073c96d11e5037e6cc86231b0a33dc63782bb016e1bfc5bf808111861d745608b7d198e1c1c16887170e3a32042f284f70a4229e401f8e130a1a03ec4ed8e8509761344759875b027a04ec09c8dd50962039c0768001007e042c14286110bb60b5c56a83750bda23cc23d878b07c2245c5778a7d1492088406f827082170a5c52a8ad506ea082c19540ed999a07d4681831911d636946dd8b7b065a2e04338830319fe08545a584ff1436324c1c6819d01d9039e4ed841d0a9e108434b849d0522126408580e681db128c1ac832a81cf03b4073475b81020a144ed893713790c163ad8304918702cc47342d78eb60b5a3b5cdfd1bfe20c41db83af03c90246048839c84371dac10d4205832e230a0a4c1490c55080e1018aa7040927fe23f859893eb04e415f49a189fe330a49ec4ff0d4124c66fe8dff10a220ea196ce631ca614d419646338bae2ba22e7c5cf095318cc25449199b1e368241dc8fb1075229e2e588fb0a8d168e14b85a28e7b2c9411346eb9b4237c4108cdb717023772107c20f04220e7235bc0530495165e53f87508337282c0cd456b8466089a283c67b032219e2277c5910e6112fe0ad8884894b1eac4c242bf84f605b44d841158f5208c411b8115050311f453641af836a06ba117c2d906b20d4a040c92701021a4a0d7ca8903ae06bc0e982bf045e02341ba82810495128e6498c95120e09643a543d5897e2da2196cde91bc60cb21e8c3a707460b642b543c999fe0c0a1e1c2df07390cd601e835f06550cbe04a8af4865b37d439e86eb058e297c3b089611cd639f436a88a6857f08d429d837505030b641a9420b88fe26ea077ca630eca0fea040c91913b622bc140827b07aa02040b6829d04e10206140827b01f60f0c1e883d513b602044ed86f91365020613880ef150a11ec196849906be128c040820a81df0a0407d83c307a2276c19782bf01de082c2528498841703bc140851104f603ec1e683c9066a0d6c1ac8aef052222e427783a700c60e7407c824b012604ec03f820a850324644ed88af04f60a040b6829d11c50a064ed828108fe26f2140c28107de0bf434c8b4910ca33dc5f5831515822df4666868318de2ffc147821519fe0c0c3388b811bd2188c6c282bb016e2dfc66381f51a060c644758d991b4a36ec5bd8de31bea1bac37f870705a21c5c38d87250e7a13e4640827b1d62398c742850713b61be44d9450784d20f141e7832f066a0d6429a864d00c6241c35186a90ba61ad435b859706de0dc43b085071cfa39ac72989609233276c37989b28d130b7c344490d85fa2a7445c832c91b313ac271856290b3018c1ba4533960228cc4744287850e14ca2b8c3c5064d0a064ed82810de626ca140c8d904f609a41e283d311c603f41bf89db154622bc27b85650bfe)) (q (ReplayFast.packedGroup 6 0x1b96372884908911786531888713350d5e5298a6284930374125424584960dd4023835682670924122824a800f04cc003889116dd04ce1bf80078266001c40885e115b22d8441984e712951786099881116c213dc3fb894a879717841e5882d146a2382217c927052a22b42bd842e90bf01ec51d45778aee091a099c133053913c62788a6c826704cc56c80a50832217a4c7c59f06a104ce0998891000e147c27b82f8906713dc20040e7931a263c073413382662b64052841910bd0af627882bc863713dc3fb413385fe04cc28f848b030e2a04237883306360d4232fccc113460f22099c04d000e147c09945df88ee177a0c1c4750cbd04ce408859b030604cc4e4813d12c52c363018651060528e627b8b0c800f0a7400380a515b21064408894f16c2217e0c38b448147037403d8107011628a40564007800e028c26982ff1022122c0c3846f08fe282c4a58963027a04cc14e8b4516c1145643083d0851b1f142b640078a3e204450589c912d62d842458b5b111a185c17f88111392282c4b1813d026625ac42f84f70a2a138c272828d000e0a740c38a810a9e244415e80a114711f16023838b86be0d42146c98d131e27245058b671276252425387c507160a325b3c61701e52d8630587cf0f760ab43d54b5b94ea182c3e787bb055a272445d43d787de0f5a5acc9c716e12c0630b8b50863333ac18c44e189c613824c4c989160226125a5c7ef06e52d263d58964968b153c5404b4394c61db45168662968336ec3924b358c0218ca29cc0cb0a712cce0e989b0965f147c4468a6296570a144a64b25818a09b240acdff076e205258ec03f02ea1e3a267cd990c46133a583c7ed0de62c1a58cc27b150d1bae2ce89dc868b3634375430b868a0c2a583c7cb10191e8649387a09607106420b87511659232617388c9074d237609588dc83cb0ecc0f2436f9c0e0dba559c0b3156522de14e88b687e702d41f948418fe62102578c17b157d2ba65288da495cf38241b74adb8b221eaa35dc0cb0d751bc63f686f10b2a0b3a56bc9490cc12b560bb8b868f631ec41234acf83f20932566ca0b1281144e60a851318250e9604b83a4953705ec5968a9b10f51e862ff83d88b37139c50589de88cf13dc0a440e981d21e821b4c7e7048e166c3f682ce86830c1c1a0432189ce282c19041fb8d9207ea191c32306d104c62338130836b13dc0da475b84f629043ad415982b209323a3c7470e9229ba560c1590f0510e621c843109ad2af656b8320956709fc0b6875a955f04fc2f24aa79b7624ba549c37f15091e9e3d38ddc917b05b445e4a5789ca0f8c52b46bb80862162353c7690d4e1aec5974a8589e6135a1d7c16d10f507961dc83af03c9044e089803d008a01a224eccb919821a7c24e4a7d9bee382a534cc9303ce3252521ccb90a5a13e45ab42439286185c48b42418486090445c49fb8276078c4d842d785ae324a4d2c17500e526664d6827092eb39cc4ca8e7492db324c3a58c949033048c0938a928e23049c40c40df822e037a1b2c71106c90b4616883648e2f1c4438b445385a21c5a1a2c45306890c8e22983228e4b2dec392493396f6378a497cb7b1bc10bd617a8b7e816f02dc5bf43199a0a0c6246ccc9f16f921ce4a1887290731bf4499419b833629823fec7fd107121c646c8a629003223443247c990e22982276c4ed14c5181e37886068eb3148c56646c78c2e1f222d7c1170b5d1ac609786b0835f223c0d7432d88fa0cb232bc7590cad058e0b18a608d4720045a0468f925e1a3a057c0af1605131623f8ada82e71da436384c48287050c0b9400f82f2003a2e9c6a30ba524e651786bd1c0d24ce2cd890d8fda20f245fc7e5117d239e2c88672811f01e404745398a7218da46fc93313f505be0b68b0682d705bc0b5823e863f1f4c3e384a6863b0c7418f462199d61a9210ac621042923760968b8891a7271c4128962916f09ec471457187a615c2304c6050c12091a43dc27b04dd1a76362869c90af13fc34f46a9853e09b2351c6a309f21aa2420c5950e5d20fe2908b488a73010c41f8841145614e2420c857107e14845a484f70086276c505884090b3249c2ff8a4490af12bc021483f8086276c531883f10ae14845a4485794c614841bf84f709ba139c420c8e51636156449385ff1286126c5c588df11ba0a8c2d58980907f12bc021483b8b561cba40aca3f16ce17c23e8cac116f91ede6dc8b808b2714842c947a79b1a133a2bfc6f30afd18863108cea8f4303e453645a78ab2169c324479b85ca216221dc7fb08751e0e2c8867881230fdc04840df824a037a007c0c9001d1d7648f8939123507960f2824a8eb70a9413946ff83ae01a2310c62119991bd64e389ba8acf159c2e941a9835204f44b146c3935a09a2338c99110562622321c7b70b3104c609a812d0262234a141c1d50505171e53d8e6a8b270fbc17e885684ef09dc1394567927a1aa2295cd851b32188c41f450b8b2623f20aec15d0c8513862758400861f153c18744d181820c3a267cda1033912f614f8b18893b13e467544999246244a21dc6c315650f6e6fe8dff075e0edc53643b1852e26ca021c9db008622ba1a4cd0306310d1e3b587a710610cf63cf8378867339cc4ca8e7486670ee441d432d8a160f6c143404393b6010c37989b2864b00fc3e8430580ae) (q (ReplayFast.packedGroup 6 0x112c2cf8375080d0b8e2a882e294e329c44468b0b150a298a043c08714c52cc64c986bf1309239e3d580e711cd20863d5824d10422cc25bdca6104ca177c30c8927123a223c44582af13b626ca572c4fd09ee198a1c8c2350f490afe51687ef1316264415f43738722298a15fc99306e5074601f847f057d011e02381d703a1027e01e81d70345027604e809f034d18c63188a62911311fc23b89ba87a7099413083d3136615fe4df847f11110b6e5bd8a60857f2b945c5411f943a15fa011c3750922047c16d401f8046007c09d879d057d2e2e23f803f064d28264e287d3125a28243324b8993a627044dd4b29922a2ca44894b1b93b62c6a5c2cb1f0ea106ae04281aa97070bf452c40a9815200a411f4b818de62dfe4ed89b28e2b010438a81a096f718644418b7a96fb2354146454b85be152a5bdc9271286247257ec5cd11dd056657e815896ef1fcc30b86ea96eb0b9c17289b895371eac4b244ab88ee074c0d2430d8a3e2a6a043c4f3095501fe0bf830d010d019e033807e96e320441a0449393c6124a4dac5910e820ef219dc6df0fa100d605e803506751b9e37389b494431db45104b6b8a2e0af25b3c9db13752d860bc8abe96b705b407d4b4f82e22caa5a2ca2d0cc52c3e23b803f01b12b4e1bf8ad284570a8c3fd822a85b70b6c1254ae193b226ca318ca2b15c22c3c31847b58c361ed41384ad18ada2c4c5684abd94c62af42b14b3d8de6212a58ac6df10952c3613d827285bb13ec16e43ed8b3a27941f6464b8082192a278c4eb09e12c1e27b83d08b8b249c2e2831a8e230b9c3884b03804200642b74ad7911a298255bc03712012026123859510110bce17f82f290b30a243e5826885eb0bd464980b7057631bc55b8c9481a71804069438985fa0e223adc16d0eb51eee4418858867700443dd42158676085251cca3914c5295e3b1818491c305ec47041b38bfa06ca270c4e114c5177e17f85de85170a2c52b47f98ff22b5a549ca9314c5280656c8b028eaf1d5c58342e188ee0b820a6c4150299237e5008a6280eb0e1405c8074809b0fe402647df8fbe237a025c31700951c460918710960322843464af1961a1f42570ca6b14c52b3600e8019120d2b2e011801f120d16c636f85b0958f00fc3c745c39146170a027c355009e0d2a122c09704891e6e3cd82e506a9285e5098a1714dd2a064e4884a94b30dd41a98a8906a9294e4e48464948b0b2458a44db9cf23ac426d46138a462bc22afc5950c26157a0c0c18104e128ee30b8a35928e03ca517c7630aa50d362488051069a2b82511c47701f516f650585bc93bb005c008837709ee0e722a5c3f90a962a241a949cf938e15924e6c3030ca21f424e5c41708320c3a2dbc6cf0b6d085610a83c8934738245174827812a202a287c7e300a5015e02b850e833322345058927104d006e23b8019003606624ccc35905b226644a3854a933303cc530499580ae162237ec0af12951bee37d86fd081107961db81e492970c444a543b594c222341da4969850a14ec419813b0a4d253e0dd81b90695242e09c8133040d23b627b8902869b2b1c1a648e18df2212e4ed89ba80cf019c02e83a28a3b09fc28e4815847e0bec3ddc18114b11ee666081f519b6212a372c27f13311abe36586c904491a962e689270c8d196e2cf859d05d1179e3fd85ff0b3a27721b1c3ef05ca018a10ac3150dd232241818cc306c6085424e45bd94c6223426c4561812e02542b0458d902a37f2102c5cb040a191a2c4c34d15960d4a296ca63081213620a2c1450c5513fe531876d1215127618a86e919120c0c2f284ff093a32e429684f90d4910be23b889c8847062c2c643978fc611dc237400785fe001a146c7eb04820a32122c14f0bcd06ce3f987b881bb037411441698a561ae205fc8831489013617388770695001e0268a630bfa265c2fe87cf11be01345318a0b000e122c12284d90a7a285427e8a75055a0a743f5816905b215b43e2835f0dca0cac05f4169809a298c5058245142a1f3c46f853d14ea0a743f583ef000e122c0b481b30f9e17f4156800506b202fa195c823169d02fe1cb858911da0cac05f8422872f17f43e78695072e16f2211c47911750e5e27489cb0d5d0916026888d14c506ce0d982448637156451142458a76092c046865a82d301345318a0b09b20fbc2458825139e1b94211894f0f8a2cec120813d132a14ec32d808d048a1fac0a28168809b147c026424186b223820b9c9c90d5d01360b984f7085e268c3dd892712d2106430587cf055a122c58089c90f8a1abc232824d063600141bb853b009a0e5c4054173885e268c30581730f9e0ab44e4824116dd268e217860b0f9e0ab41bf87bb06362724232499b911a2b324b7c4b10e4d25a6217860b0f9e0ab44e4859b0f76119246fc9cd11bd10be28f85df082e1064217439787320e5c59e4509911a0e1a0c1c50903050fce355896287130f741c483f282670d641af81329297012c11f46af8d5e264c2cc442f830e153c14e8a8084831eec2178464826704cc12048e185b20d52232c7ab12d21c3423245bd8f9e16f242fca630ec60fea003c811000e298c505894b0a0225bc3d141b3803209120b4c1b302d1196e32d864d10152126531876314221362419c53b10be092a08fc047069d046608c811f049520b630b89431505) (ReplayFast.packedGroup 6 0xfe411f8947005300a40aa40d781ae09841328b8105fe276c379857e81af0b6c17280ab07f210cc58480d7128e02aa06bc0d71701116623f84590ac9160e37789be8ab71bcc562433b8fa20cec540414b882a052a274c9271671125e38c871b0f0236921e1c23f06ee0f0a249c9e51561111e1fb809505be2772222c3150bc9082e4ed86f30415076e0ed873a8793243c1e4442d85ce2622208c883136d0fd606380e1074d0f4e6448302862322441bf8692860b202c39e42e985220a84536422d93b226fa0f8c76d04dd07be34588cd16e1074666c8cec83970b942798b09039501b64e381d080c3018403683a2839710543cf80a902ab009c1a540d78822299c188802705d102ae5c080ab14c6186406b841708321d4453080f281af02ac13283730156099430c8a61124e0e1c48b40cd93b6261a055cb8102aa0fd406687f301560b9c16d825b0c321bcc0f883ef03de276c06b84fd145a25f44b881cb0de60bf43f982e70b3e165422485830fa608b404b8aa10cc508b61f782e70936125c22386850b4215620e5c72f0faa0f4c59d40d783de276c1fa86f303e20bf416d83ef019a2e040aa87f301560b9c12d8619085a122c0e5830502aa035c2ca844915ca282c53040d783de276c1fa80cd170218643f980b104c2096c1288445031e025c4ce86cb0d921afc2ad8005045a035c5304305860a1654224858315a60e7404b849b092e111c2d08558885b1fcc058834b009e167c222818f012e267436586c90d8a1afc11680050b510f4e0e48224860b1fcc41d844480ab0c1402a81a283df2e041fa840f03dd07c6379815507ea033430c87f3016202ac2ce89e10ce6063c1e981f116e6233c3e9859d105613a435b824c87a70fd406686190fe616740c789e102aa02c41e988cb0ce21b1435f85a887a727845c083f5081e0f4a0f8c9c1138a13a20f7c9db07a5070e4f08a5c82ab2e04055882f1052186412d82db07ea034406780cd00021d440aa81f105ce1bcc18983ef09261fcc3e187d30f8e070c2cf834b0f5a07bc3408559085a1d2417641ef8936025c0f741c38ce6156c34086bf038610b235bc6bf03851a1635f834b13ce0bb43a484e88cc70fbc0f7c39d14c20dfc4fe41c393aa1d2439d415583de07c43f980b105ce1ecc3b68155105220bc5c083ef0626070c2cf87d50ce61a140278a611416193439f839f076614fa0e1c31307de02c42c4834b1676198c24d809703860964117835f06ea050411646858916198a0e1c9db0f56070c126466393b619ec2ac87ab03870bb40e581c313de25921fac61907ea2982325c3ef048117461578ae08b7332e427c85b889f705cc126442190a21fc4498879d007a26c40d1813d13fd0b8e5318a9309e6298426b89271616245a0aac2fd0eda13ec17141538a6e1ada06bca0b071a1c3409e84790656014a069c15502a6035c210841b002a004406945b5911e086a2d5c86711f914de04e8b130f4910d651685b4885b12845378a0514050fd64468a3c857f0c7c406424590b608f63d58988815702ac531823d01a214dc067854d170108f630c8a6101e5064e4e4842c81cf08f434280e681db0fd453640ab8a6e096c30c819301561b2c364824501da0afc27e843312a10afe12d8537032602ac36586c90d8a09142d5855f156903b63628973057e132c07642bf8b56157c2048910848b2bcc27e84cb01db140453040ab93b614dc16d825b01da032406280950ba202ac3798433086e1e7c5338af316ce255c5a140ab9372260427e8b1f148202ac053890281db1bcc4ed853704b618643f980ed086210cc21a8437048a101c3258a0909261fcc4c988e710b60afa325c98b145a2c0c2a0822506ea0ac43ea40ed8926276c30c89850c961bcc25689c501d9192e4ed898109fa14dc4dc89851662096c30c82be8ba326144c58433086e28b4579444b84b2063c1ba898e878f115423f8b66857f1bcc4ed84071322124c3f98a090ab2156c473849b0b3e165412c80970ba208a44ac82330ee60f1c1ba895b06a2116c59e419393b614dc16d825b0c3203340c982bf0a6e103c5c042bf966226e44c0898509fa26442ac849b012e29fc5c242458fe6112c52e82bf0489064e29b8193081e2e020c9c6c9019a096c36587a5046614dc1c886190fe602c406780d10c96167c2ce83ef05fa064c038823f014e0dd41a94193819a186412d85370fe603044ed86f304c2094440781930cf6126c2d584fd0996254433189db0f45198e2a887af0cc61f92407c6190fe602c424989db0de61eac4a884fd143e16ac24d867f0d02235c4df47e592ae26fa325c18f0cde1eac2d584fd12a1165e11782e112a9154632582e1034114de5388a0916f61bcc2a889db05b6186440787f309262a142cb8a8514e2203c24986f313b628242a8825b0c3216ac24d867f0d0214dc4a88a1f11ae26fa2cbc985108214dc473849b012e17444ac82550ee6165c3f24959848e26fc4ac8b00950b13f427b850114c1203e40784fd09ee1404530480f96f629c404a80cd0aa2276c12d86190d5e26044c28a270fca27cc48847e58de6276c30c8a850fca203c48a4a858e6e20340ee880f122e22345304a7184ca1864531890906fe29845858927122d15464ed826507a629c4530440785fe26ca1e9c6f307a50b8e1f787f31606150417180970faa))))) (q (q (q (ReplayFast.packedGroup 6 0x18d4320863b027e2ffc422884d0eaa13dc1fb808b1616245c4a486691276026401082d905ae025429886870bee08ec10c8a6e81333254649875503ba2984320863b0946285c109408b827e2ffc04582d911d9022e144813f17fe0c545f5863b0c8213dc5348c95192607b448384a301160fdc1d0839d05be02643e580b300ea26b437282a9075a1434184409994c2208c04580a30742139c1dc858e810712bc5304071990219441e940678f720d22030c27b0d85016e2b18ad90801015617e8996803b298402a8265003a14245b7405580aa276c3d1405584ca00741b982fd14ae276c379805b0fe6034406080ab07f20984128861900aa2a841bf82ef170e04e453086cb0f1a070c39787af0b3e194c2a882b5041208d42cb405580b61bcc13282db003a0dcc06b82fd0fe602ac1fc826104a2096c033805509fa015c03084c50a6e0f14482855b1702006c12580a914c10186132801d13b61bcc13082fd00c211fc219406188de26ca02ac06105b602ac128826101ae1fcc02d86f304ca00741b982fd00ce276c1fc825b13021b2c3d28b870ea20b7c3448a9501c214ec02a847f098a12b4027405584b60b6c055825104c2035c3f9805b0de6099400e837305fa019c03089db13021b2c3d283f9170e1d4416f8a950d12038429d823307220154015894706a500ae015802d0345018616d80ab04a2098406b87f300b61bcc132801d06e60bf403389db07f2096c1738877152a018405583f905b60b9c54a887704a2098406b87f300b61bcc132801d06e60bf4033825b0d9625dc3d28391170e1d44344881101c214ec02784c502a62d8c2cd8a6080c31cbc2cf804d06a61314038859109fa21dc17383f90e5e22142cf8259009a0d4c26280e50a6e0182038c53700ae2b2402a8ad080cf276c1fc86c9152228b455889b916ea056c39b859f110a013454a835304b213140728abb00c30154125405b803a09942ef8b80804b11cc350401d804a1bcc06b89db003a298c13082510156096c02d89db0f4602ac01280d713b61bcc3f682cf10fa167c364873702b6101c130825111122aec5c0845b009a0d442d9898880b7016c4ed87a280b7222429b87f313b61bcc2038947136613dc37989db07f2116c02d806109ee1b2c35783a9011a15341ba8027069d0186397859f00c20d441ba825915b501862cf8723009a261202dc6f313b62c5c39b859f0d5e0d44046837480b337f46ff8851106224fc0018420804b2e0401287ef003a298c06b80ab05b6252449d89db0de601641738aa513121e4415f405987f206d402c4025803a298c16d84f701560fe4130825104b601844ed86f3080e222429b809f00b60b64125808d00ae089458f8377036200940d1406193b61e8a02cc48b082e016202dc94707f229640468a370451016620c815480af02340308228803b016402b826104a2096c00e808301390076033805900ae02ac1fc82db04b6298450585bd111a2b9426a80dd01061aec04c801d000629844468a0b00ae035c13082510d76204405282cb059a107c038844d124e014c0ca805a80e310741058070813b14dc226820a81330fd4125408380ce06ca038c07100a5019e30c82db04b6094413080ab07f2035c02b805901061d8c3d789db0f66101c04c82e10a6e027403380a713e627bc27e8a61124e034c001833500a6204409e82051691034e2b680a9079e265a054c4fd07f20fd429c40678996135426089f913e2298449386bb102206641fa82050402019c56840a78a02298204ec03f158e153c0528327152d02664ed87a28107015c4ed845b115d019e001805b827a2d2202cc99b14c1015e02b805904a20984132825b03e2020a02cc0ab00ae033c06280b900b6016400980d707f20b6c12d86190fe6019c04187af1702027427e89f7045208940698099014d027604e859f132626442ac86790152132c2808a608153264c4c885590532000c3d5818911de1ddc3c5801a813b254c0da850114c1019e12d80ab01ae015c02c8b81128e0fe423489db116601341a782d906be0274033853e814f07240a840838156252449d805901ae096c04182e7014e1f1c18f87d312a2128427e89d50d5e2612053c619119d020e05583f905b62c240da84fd0a02298203bc2ff0f89019e36584fd1301015e5c08077015202ac1fc83c7014e08fc0138947129224ec2a782e701ae0b6c130825104b6186402b8a2d0d9226044c1831f135e288202bc34f06be0b6404e8067099613542608057013201841ba405786be0b641148395011a2c1c02b807d13621b1c103406788aa029c11f824f0836019c041842680cf0b642bf87630ee6102429d88df09fa14fc2b6839900fa019c104457f95ae136206ec08d0996135406e44559416298204ec35f0a761e9203bc26104a2096c132857f013a10642d0809d00e201dc1e382d904c2094412d839108aa276c0a987a28b4307c45a2409d80e201dc1e382d905ce035c130825104b6082c4dc89db0f4a0e440c9809c8aff282c530409d80a6027412544338de6276c4df43c7878e132c27e850114c10f1e2bf84330156251c1fc826104a2096c30c85a10de60f1c4ed8b8108d21e8c120804f15a1168651086fb09fd15fe05583f9128e00a42a68b80886702ac1fc894700521ebc53085bd0a9a2e02008c0170022298c209837882ab) (ReplayFast.packedGroup 6 0x15cc2bb463f9cfa17622bbc86b0aed18f616d830a8c7737c43118210805f214c0174635862e39f419186d505b5183e2e1832286db395c307436b86d638241b645bf9c0e16fa314c6cf1cf5186653d8e6c8c2b25843b8460f92c239b2302cdf71c19180e6fa87388bef37d4706430186021c2a2fac3010e0d17ae75887888b873ac436c43179d661e22181ceb30db90b6e75986d8851f18142e14031862e00c20b7c0a3051d00d6006803481470b3c16d402f805e0c0a03fc0a30c1601fc3b18a6511421f2c451877a814700745c0851f02dd01fe531807f17022b6414e8187003a2c3203fcb810bbe2e0428f8a630ec6299445088a30c2e1f2c3bd4049809201fa005c00b0145175650d870d0f56190a2b4c3f907de03ca0fdc9db03f503962b480e50ba9179613f89368bab1d1c3a641a996be06a20eecd8f1b42077211ccce3047233820aac9d1138205522e2c72b0e5a26ea2dec8570af916de0d98ddc88433224210457f999a15fa0cec19d072116ce57485a0872b36341ca457f934215fa2d4c9a110ad0fb666083ec83cb0794583439586d20e5224bc93d092d0d3617283f70699168e46b89bc8a0f084c283824c835704ec0d544a5881a12922b3cccd09f2159a2d0c623154d165e27c865e8aff33542bec4f91641154630685379bd237c2298c2a30fda08a206bcc93192a29a406b89068677363419d44078b3e101a284c247055e2b72275cd8f0ba9133e448888d09ad132e4eb8660898b1a0c17041598b3a056447c44ad82e211dc3d44071859e01c463743ad99020eb21cacaa7072a1e046d044a9806a08fa24bc62110a909ce0bd827b04e50f1e2be83c687471fcc36d82ea84cf0a8c3f98266831b13dc1bf83a280630634018447387f20fbc48d445586b60fac1aa443592520f7434943a58cf220d41d2443394c20a542a342cf859e0c0c46c8ab90889109e5ab89071279108e5ff86830be910864298302883f214c49e441d82da22da20dc2fd0c95026e511809b1299101e028872e812313cc1728090880700741394401862a07d21f6ccd506310f1e46d8a60827f04fc18188d915722aba1d6c08f191223640388c6f155d019e380806683a30c0418a870703ea0742017c08f005d0e566de892e872336f449943899b7a1c921c3ca51092d0da65288da6869f23ac24b433b91d6369a17ac2f519890c9e17a8cc680170bd400540b7816e331218ac0b7198d0c0605b800a851f0a3c34f42e1851e1a8216dc28f19850b3e18a8602859b0c54374413f827e180a092c11d024e04944ed85a28597148c40283d6857f18442e242a98c1e20220a9c17702a509e65358a6284cb04f438a4035860200d2130c4fd104d08963b78adc83c32204531405b94c613dc1c2805a82030a8c04b81010cf1063e02d8a6282b3063c0ac40678e0e019a045c27f011507461a482d080cf019c16840a3999a13e4385408f827e1ba2041cccd09f2074202bc08f044a028c0478225057602dc0f0827d00ae023c11282bb016e002c1308cb9198a1c1c38b87b90bfe020c1328b470de6276c4d9426594c61db44674057999a0aa414f84f90e2e33b466c8cc5197217fc13c826500ad09e653187630309028e15d80b717fe04fc57882790e2e331c3dc8cb90eae07d202bc1850ebe283c02b89431652225c31f80a284cb14842f58175071109863ab808f844a0aec05b800b03c233dc229827905521c1c5788cc5027e32e45ff826502ea098441f8377011e29844d684af088d09865318a61111a284450a422584c231bc11242a9999a002c27c870a853302dc13cc00b198e1c1a130c2610dd202dc0058c6f19ee114c3838cc5198e32e403884f90e16333419d82c5086a298a130c261027e2ffc46189db18de1e8a132c0b3053e1a5a130c17b18de27242b241e18602078413081e10dd202dc0058301001a33dc01a8c811912273466387070e2e1ee40fa87571971098622986e9016e002c0068707198e1f44038803483c30c0409f8bff113d077e3b581df03c20f6a12dc6ed0fe60fb212ac8310d99094613d82688477174c295420f89d6083a112c9db0f4508664f28368840f16dc2544205911a0e1a073c0e7094d07c640888250681077626789eb03390726531837f1495070e28f8422836706743db87810d69055e08381570ced062e000818a833718442ed86ea833309ec2ae4189847e00dc40a418192521a4a0aac98d04f1054e20c8b8682a3148c54c41078c8a1922082c67f0fae2bf2072cdfd11e237fa070cd990c461c7206ec8b906a1035e0f683ac80af02cc14f88ed012a13dc1fb82d915ea015c069824a8157298405586ba81a70424022810481a3042401c80f0813f29840cd8a0b013d02ae4088542815305b42014083810602a4578813f0eb22ffa054c08315e20c545f5813f17fe0a7c05a82891702276c4d986f904e1029e0838af681471bdc30a409f96e2150a04cc03f08ee0f7418380d881072bc40418a63062a2fac31486410132244a04ec0e10086298204cc88d14c1022e0bd826881072bc418a8beb027e2ffc05780830576022c1818c8919022984578831517d604fc5ff8289013a276c18a8beb0c7a18a409f8bff0bf625fc04c82550df9027605982a50301020e0418af1027e111c5ff40998bf6270c4bf408b81062bc464a81dd1926298418a8beb0c52)) (q (ReplayFast.packedGroup 6 0x3a40c64191836a19ec2e485c1032223dc3eb849b1292168a0fcc88f135107de5f582cd059e0c543418bff014617d41a48365069e25bc1638761062e0c8c16d87190566297c3368aa7072a2cdc1e48d990ff618ca09acbeb059a0b3c18a8bff014617d41a483651ca6398c4ed8a610b9a37541ef8d85069e08ac09a88230a5e163c0fc823d079207da115cbeb059a0b3c18a80a30bea0d241b28a6107be36141a785351ca637544b6824d042a1ac41ca88a5096237fc39241f786761b6a0e5cc8117d60b3416783150d06028c2fa834906ca276c53085cd1baa213433e85910b0a08540838d85070e0e540af84b1058e1c8c10884eb0ba6333436487fb0e6106d64ed824d0baa1eac35f847f130a0cd419988c882ab29844468155124e244a0b0c2690df206d20aaca610b9a1a741bf888d09ee010c1f789270dda29e4219824702aa1f5c33f864682ab29842e683bf1422084c34e89db0ece16ec2d6809707420e7447882e71662169c2ac824d02c2191c0af81550fba128450141b58dae09b414e87328087010c53087ba808717fc322822b14c20a3c07c892705ca004450d81cb13d20e144318917135a010c1fc81b500c201cc3a341cb851e03e4376822b14c2249c172801109ea276c26b8abd087210dc13d81f703fe22f40da83f9122e223c14b88890f821e7c0498227153e29520dac1b50396018216ec65709d108ae530828f01f2249c27a89db0b3a251c1ec82e3111e27a44458437052e2af438581f71522089c11587d481f3123c172801109ea0dfc54981c9107e0bf443783ef082a03e416e839d0ea205e404b86d707ae2a8c375873915390a3e53089970d3a298444688d505ca13d41bf839d012e29e4376828f048d1d3617e89968e930a543d0448f891e0a845b5474780520de239ec28911791b6e4b786db058e19b452f82b30f0a0c5c19182db10ba1c6239cc48306ba0d5236bc2a30fe609b22bbc84f1cf21e142bb8738829f28640a745cf8dae39e42e7830a8e73173c36b830a8e5b17fc4cb463d8c7a2982394c5ff124e02fa2ecce790bb118d63b086348e4f229c5304725858e1c9231ec82311ea1cfa19cc4b1058e37c43028a5f06720acc30a83030e3218f2392c7610cda0c5c52f832305661c6416d47239be2181452f82b30cc60c5c19182db12ea1c621e5c12d026a0f2a38dc175170d10861d6808f084115de73f85768bb339fc2ec43039cfa0c0a25cce7d09711c6673e85768da3395c36843699b1e0da22e7ce850b9d0c5e74283168bd73a142f546d79d0a1b5a301cb410c050e261c48602896312c430145f396821c9a1c8c3890e51028e05185f2836706cc1c847158366377a0ebcad903ad142650e85088a4b147c292461f8c3e298a20fc6f315c5009620f8024851f1d9c147470b947617fc4a386fd0e0f09ec45e4701868e11ec1ed46fd8a4203ca37dc9ad1631199600789a5047d053e49689c50cc9011e0a78491008d0efe5308a1b077d161e2c38a608a4b103429246ed94c2286c445889a885f103421745318a620c12374c9c113a626fa207c2fd0a4611dc161840f113915ee2bd881281032254040402f805e01c22f8cb650499149617f842e8093032402444b3887e12ca103ce530a6a081a072c0e50be21fa439b42198c02182c292419b8fda066c10c42e197d62ffc34182e08dc7298c5158a0b110e237a313ca611416189a161c52305851b762e686248db7188c55343c9999a2fac5ff80a30791088e0518cd484430884111839c8d3b1bbc34e42bd854e0af21e4ccd5079109de174827714d91b6613d801d0f991b564f187f88d9f13e431046c7800e31ba2decc6f014632e42de464f8032193a361c7510851089635582248c9f00843708aab0c9d17f62fe87cf05591ade14e87ea844b1b8c112425182da0ebc12882a31669142e33e850a887b0b94279843c876317fc1d88498815309ec05446b5816e17d2350c623154d12f637c86f309790ec64ed80df11160ec230cca430a55136e72b86d10c32136a277c75309dd1a7e48382f68d170a7c2f1461f940e187a344c297153d1a165f5868485ef2fac5ff82f6884f16e4295442397d6108a11cccb910a21fc411c84268b0f161c126468597fe1a0c012467789f20c62339c0e51929086612d821883bb32e433685f71bfa37fc4288df111f60b5c6ee856703b9136e73e84da85ef1a0c17b44c589f2333465c8beb098a2d5a338ce590c3110ae4e4842a8b7b15f42de887f02dd19a64e486df1375198e29a8614858709ec16146618d9227942ce87fb084901c6166807083a7074c5318a610cc201fc14e827f02da238a330c88d124e1a4a32fc9db14c628344e38ac50b061bdc204852d0ece1d943d8881b14c6211c50689710a79194e19381f48c6339f472b8e6709b7185426d45e58a462b0a184ca63113218c2162c5c30615075e20b84190611074e03f86530a422984162816d04fe0a74138861b01e6250c28b850d0a3e13dc32f866103a60fe40eb81d903aa24a405e85650bca01b443083d102720dda330c03f04fe05b40d1847f0ac9197e349888b111e26a2329c07f04fe22f2325c811035118d61598e850c6901d603a824a8613153c18442c580fe0b1432243cb9286220c1e5464593922c52321c3f7012a034a265c7ff1292132a320c88b0d2515de74286d48ae7) (q (ReplayFast.packedGroup 6 0x6f42b68193022a0e22023c0bf053a298420e827b02da09c402380c5019202fc27b8467012a0fdc25783c2808f37546c28beb059a010c65c80b7010633dc1a484f9199a02fc14e81db106e2c841ca816d083a384c42986b50e2e0d3c5308163095e1c2c2b38de903ee14ac3f584b10c4637c435c81610bee2b9c1b882151cc6011c4188390842b171c162416397d6058c0be41db97d60b3c0b1c28f18dd02fe05f8b8082c336646f48d8509f2333459083450471041e33685f71bfa37fc4288df111f60b5c24b8210817f041c53089270bfe02fa083c9db115e36140838d8502c5041e53189db04f629844d98b5d0df2041c14f8a770f6a265a083c1071bd23754021862309f232e46668beb00e220dc67b8b2114c60d846cc8855042237c416680b701060c6419d86b506ca0e1c55386031ca632044ed85b118de111453081dd068615944e289c114162234082861f0a261934493847317fe058434982150269041e6f48dd50086188c27c8cb9199a2fac038883719ee2c8453183611b3221541088df1059a02dc041831906761ad41b28387154e180c7298c8113b616c4637844514c207741a18565138a2704505888d020a187c289864d124e11cc4d986f904f617fc20f8269132e2ffc0b083cf03b6041a10ac3cd03b70bc41b5416393b616c467b8a6102c6148470989b30aca29e412a86ef138a076c15b86010979058e6ea816313b6010c2d885ff14c2249c6f4862309f232e46668beb00e220dc67b8b21059a02dc041831906761ad41b283871baa2a9c30184f71ca63204637844506c226cc4468a0b0aca118423989971b321be420f891d05e211fc4e289c1065a077442a8aa310f62ffc4a482f70d060d0c10882a10d7a1ae41b58ae7042a0db41b382c50e0216340ef8e6306ba120c259416382c60a7c2238b250df5058e4ed80430b6217fc6f4862309f232e46668beb00e220dc67b8b21059a02dc041831906761ad41b28387154e180c7298c8118de14d45ff84c509d616dc6f885f70686058417182dd1cc603e4709816282c337a41b7816115cd0bc65668acb07a218f4393896c832336646c28de919022fac637862309f2333465c8bff0d061314360852b159a2b2c0c842399bd228c44d18169847205a215bcc8117d631bc222804309f232e46668071106e2c846ea82cd016e020c18c89db115e36141ca8de914c236640ee8a5f0c4621541088df10d6a0d941c3833b0c06394c1a1853517fe1a0c262852b056e1ae435189a3144e0b720b3c3b30a7504a609480cf02ce0bc43bc83ff0ef90e463668214856f37a402186231baa13e45f582cd197202dc0418ccd00e220dc18c8b2106d22a9c6c284eb0b6e37c42fb8a5f1ca61ad41b283870c060b1c5308c811b3214ac35c89a3042a1b3433982b687130d7c01e86fe8603333427c83008087010c37989db1365057e52f82dc829f1f6c0a786b31392132c2ff8927143606bc0af8a8f0fc2230216ec61506da0b7218dc67d0b1623f2080ce6302010c5e163866d14be0b8e72985350c2a0acc16ec3170e320b6c18542c59ca614d42bb42158ce2394c29a866304290a3e4ed866884db228445189a884ab17e40aa41359ca614d430a836d026908ae5318996842b1c6436885ce8427171c3c285eb0616170c29a87188103020453141f789d616da0edc52112fd072e2ff831a836b0e4457f8388820f394c29a810683231ae412a418d8566185409a41639462268c0b0c8510fe21a7c35c415f87d2249c304857b148d055e2238b5482ab037c4d440ef928a1ff2021ca61008629e437680ee826b17ac38c82c4825f076c39741078c2a0db42f587190c1d04165318a270a79033e33e87828087191467b80430a42033c095812f096a17fc530892716a2366431183b11b0a2fac1668c6f059e0c542fa84530e3a12bc6f48e130d0637547298a1b14f21ac416e840106922cdc55384b1058e041444689e9114a37fc3368a5f0c2a0c5c18582db0e320acc1b68e6314622c8c6f883c90f4d041653085ff124e244a074c15f0e75033e2ff8a6114361bb453c80cf111e0a5414b86c5149a1ab41c685590efe1a92067ca61008614842ff89271225010e2ff80e90086298444184af107e249c4a18a6114362c6c4728587019e15642ee81568203394c29a8634819f298425789db0b9a15641f28647020e164446e82890aea057c15186d7117a09bc06786f9135a1cd4000850481d3191453080e9124e17fc27b804313b6173408083f7053e1aa404a8b25001e111c08286af078626b413782890d4a05743de86810cb217544ce89170a662c7c267410181d21bb45308a1b0c46249c70985ff02aa31bc6f480431cc61a0c4ed8cf717fe058444782970dea361408081350a6a394c6ea8a61025e14bc0fb4135826a320414e83ae82c331bc5f582cd059e0c543418bff014617d467b834906ca298450d85351ca6249c70985cd1baa058c34383d91b0a36640708b37154e12c41638761062e0c8c16d87190566297c33685f71bfa21446f888fb05ae084442a82150e0e3202080ce5314c2173467b815d0e7a072a074c5ff02aa13dc02189db14c217341bf883f0392139c17e83ef124e1bb40fc816310c6084c34381910bfe276c33e859102ba041c144804102be05841e2857111e611fc23d847d11c22a8c13782a10202) (ReplayFast.packedGroup 6 0x4dc09781a481232984048846e813b06bc0548a548123133c055408986662c1a038c8590ea22d42023c67d0b2203a434a404388420c9a016c9d9026213ea012c2590479008e58c801d1619003e00782fd14c2249c3208154801f003c012869914c1003e0118a61124e011c007802d003e2724373402d8c16009402189db0d922cf410586f30fda09ec41e87370276078c28c80410caa1924119820c801f008c0078645003d003e023802304be003c530888313b6249c01287fb095e0f2c2908587083e056a007c023008e09ec0388dd5001e00b4023400f9c2602240074071808619144ed89b30df20f5420f400f9bd233dc5f582cd008632e405b807100ce1ee41a48acb19021914637844500a20e1c6cc85b30962188c4e78d8510aa08446f8860514be0dc40078e6305c5003e00780910f3e0372023c0470046191400f40478c6e37540118a610c4602746cc804319022fac5ff8acb0d061914637849d19ee290c48c82111972108c16680b7005e1ee42d486770d6a0d941c383690b6606d44ed85ff0a6a22bc29586bd0c0a011c2908e13095e265c52f80bf06e2394c16e4047804629843948dd514c2188c04e8d99008632045f58bff15961a0c3228c6f093a33dc5218919042232e421182cd016e00bc3dc85a90cee16cc4ed88af0a561af430286b506ca0e1c1b481b51bd21ae45738371008e03e473182e281f3188c04e8d99008632045f58acb0d061914637849d19ee290c48c82110a561af42ff85351ca60b7405f80f91c2503964ed8a8f0dbe0baa04ec9d9004a198424986c90ff6167437c873104f627ea011c645004501462d4857c80472e04011827b00a2027410c811514c20144011804304f6009404e816d054a0ebc7098beb059a32e405b8c6f059e1ee467b834900ce188c49380e5004609541a640e587ee03946cc80e100b2044a08aca61124e2ca2089ce531cc637a46ea8a79139e04546c28b37154e12c418b40e584aa298204ec05114c212bc5f582cd008632e405b8c6f059e1ee467b834900ce008c028808901c236641fb8de913b6009453086990c46249c6ea88af14f2361459b8aa709620274286851701ca008c007802514c21a64048879f01b9039608a8e630c4637545f582cd008632e405b8c6f059e1ee41a489db115e361459b8aa71bd2384c530802501ca1be4095866d10a220c40ef870106ea044a095ca5f06e20b8a072ce631bd21b244ed80e5130e264c19f8e53062d039642589c51712398c6f486c913b628cc072866d14be0dc417141158d92276c5308699145a223450584d309922dd44c38a03074e018c49f8935088103762238664813b008c13d802514c21a64543817502ad022612a8a6080a3008c016c02514c220fc34c402394c21ca43228023004a1a645304023813a01447318023005a124406e87c510622fac1668043197202dc5ff8683005e1ee435a8c6f02de19dc1b280e11b32188c7098de91ca637544b782c71702010c5ff8beb0d0631bc0be8cf70b7a32e40b782cd016e00bc3dc86771c2614d46ea85b30cda297c16e8a311be2022410840dd804617fc4a380f314c1027631b8beb059a010c65c80b717fe1a0c01787b919ee0d24011802d013a3664637817d0b7a2ba435a82d1070e394c4ed8c810c46384c6f485351baa168430188af01120b1c1088df10c0a057c05fcde91462268c42887f10d72241c30c409d93b60094249843b0dee1d24530402d80462984396402380a2398c01182e507de0dfc0288e6309e60e7404b80250bce1e6c21882f90a41008e1bf80511cc613cc1f78363017e008c29080511cc60dfc279836306ea21bc1f782e5004a09ec1b087fb04da1e6c1a98431013a167c5308321049620f435d803d005a1be432540bf90022982028c0bf00a10326011842d170502fe530872880a30144012869914c102a64ed8688811321544e78d8480a319140288b8080ab05b41d78275054e073c0e680dc80a337a45f582cd008632e405b8bff0d0600bc3dc8cf706921ad41688a611baa011c04480e11b3231bc0be85bd0b6612c431180a91bd22fac1668043197202dc5ff8683005e1ee467b83490d6a0b445308dd5008e02240708d9918de05f42de85b30962188c02882111be2181467b89cf00aa0dc417140a99c26273c6cc8de91b0a21541088df10c0a297c1b882e280ab37545308de90d062ffc0218beb06de2b9c42887f100aa1ae44838c810c3102262fc886503f101561f780251bfa37fc428833f11f6008c5c1812b05ce276c11e405199ee010c5ff8beb0d06058c2de8855139e3612023c02514c22234505894104f617fc4cb846111aa276c5ba89b30df208844714025804a276c457402594c202fc0238a630a022d7427e802504c218ac028860b0eea015404485f90ba100965c08dd5008e298c53088010c4636146cc8043197233340ed883709f22fac0b1868317fe0094310885504220b3405b808306320e542f08de91be2181435a8717069e12c444688d50bfe015405f850109fa193c67b829d0d6e2d5c1468375004614ac4ed8a8906a6398c35c82e715ce0dc410985bf16620cfa028c0bf028a0524327888d124e01442fc8ae10286107448940518bfe23543a6805106ea0d4c16f8a410151011e0238b80811302fc04482ab0fd60dd41fb805106a208bc4ed8485092a)))) (q (q (ReplayFast.packedGroup 6 0xb6007848b030e0bfc2378475000e09d449382bd0bfe0894446857308c2247440c820f117222a2015c5ff128e142c53089c90bfe003c4938a8f08ca00b4206859a803b2984011802700b600ac007845b08d201fc20c841702e211dc25689db017e00dc13d8555008e0e1400e8188808f1fec364800f08b611a420685ff008e13f425b837b019a07ec17389930ab201541fc804d1152167c1ba8a2907490156058844b0f55011e37989db0ff61b2426585ff00aa0fe449d82410496096403182e7131208f418f804680ab276c3fd80b1089609143d582e701e60fbc03180c8806f003c0b884770bc606dc0e681a506a200dc18e8377050e21c402a402b8996003c20685ff128e2764098802b144a298449385f90112251c2ff85b516961a9c157829b137e091c09b89c1138a16aa044ca01122901fe530800f13362804396405b804e177c007402b8a16059426387ef04a1009e0138a60805317e40cd402780520dfc448800f0046009c17f89270bfe2a3c3fd86c90056276c36f845b1552245c421859f009a1292015c9270bfe2a3c3fd86c90b3627244ed84250b221192014c0230ff617fc013892709ee1fdc19580e4804f009c014837f11222dba014c027004600a4015805b09ee135c2b1887109ca003c17f87fb0d9200744ed827305220a8445c80718de6116c4c7872e804f008c0078477005200ac02d82ff09ee249c3fd86c90bfe178c596817b04f6276c10f815301ba0dfc1c2838311220ddc0138037156e1f040d284ef00fe003c17f845b00e2022448b407f801e11dc493859b072e024406585cb102201fa06ec023001e00a4015805b0bc60a8414882ff13b613dc2ff84d70ac621c450084e5117201c2044c375009a009203fc7ab16c501c63fd800f08b60d442cf8a91024a1bdc4bf405b8ff617fc375894713ca1e540b2402980520dfc3964029801e008c4cd89db0bc628b43fd86c90bfe14944c082e704420fe4058885b1339008e014802280a7003c345829f003a09ca011c00f053e05ec011402b801e0bfc24383e7081a00441c283968053003c014829d0db2178a014c02b00522982018c00f13b600c417582a303e500c650587050e061c2415688c48053249c00782ff0bfe13dc4ed86df0fbe00c42738a0b0fee166c509805b03922244235845b0a9a0f6448b83f91276252422b85030d96014c370802700520d441cc856b06e9014e13380370cd60ef2018c1730dbe276c4e485ff124e2a3c0078a530e1a0ab42fe8741136a0afc144850305461b2c362826f0752062c2b9402b94c201c400785251cc6276c13d817b08ee31bc27b805308b600ac007805308b6298403885251cc60bfc4ed827b02f617fc26a84c1141622344008b6911aa090403f801d0fe61bcc2ad8089056a080c34d853b00621532044ca61124e003c23b82ff0a8e150c5b68811066a022203fc5351bd22fac166868317fe00bc18a81f5060213e46668cb9106e0c641b286850c420e1c6ea8a61100236642d984b11ca6188c6408c6f124e135444684f71416235417885b9123208446f8860506861d84211800f19ee2cb4500810b1c26064411c8a5f00fd00ae06e801d04e60a44150802b0cba1fdc37987f30bfe251c116825b10ca056414a838d04ca17ea015cde917d60b343418bff005e0c540fa830109f2333465c883706320d943428621070e37542ad8d85072a12c4530800f08ee31bc17f86231902108c29a8e531b3221540838211068637c43b080e90de61fcc27b837f08360cb443888b906a2167c0158b170e5e2aec365871281d3384c52f82b306060c8c16d863f1cf2213c51889a31bfa37fc42886b911f60b5c21340dd94c213e46f4800f19ee280470980dd1b32249c2ff8b5081bb14d47298beb059a1a0c5ff802f062a07d41808ccd197220dc18c83650d0a18841c38dd50c46320421184c506d22a9c25882c70ec229840ee891914be08441598df106060c8c16d863f1cf2213c055ca31134637f46ff88510d7223ec16b82d280ff1b4431485c70c7e081c25c832280a729844938dd500e2003c2928e6304f605ec23b8beb059a1a0c5ff802f062a07d418084f9199a32e441b831906ca1a14310838705fe188c2ff85351ca637a4102846f103e166c055853909120ad42e588110aa61cfc03f80dd0aa6003c23b80e911aa04f42a98201034e014c27284c303c903a646a8811124e25943d5869300060c441968861160d03761b989df1c260f642728d990e0216cc4b7866d058e297c3b082b306060c8c16d863f1cf2213c5188df10422215424c8d8480ff040c088810d1546007413b407180e21f6c2ff8a61124e286c1568a8f14a501c613d807100fe22f2038ca6114361734493827b001e05ec23b85ff09ee37a44ed862305fe14940488e63082e106406e8927001e11dc2ff880100e21b7402081a103fe0c4426e40dd81ba13e45f582cd0d062ffc017831503ea3334637822306320c041b280e11b32298450d8dd5190217fc29a8e53001e1e1c3e588d319ee28046c28b211c26265c2d98855096208441638df10ec2181452f82b306060c8c16d863f1cf2213c51889a31bfa37fc42886b911f60b5c11d40dd8d4a1b743de815d00821eac2ea819903422d8c4d588230ab21d2c35f8502817f29840d786ed001e11dc3648657052e1fec43a8a550082) (q (ReplayFast.packedGroup 6 0xb2a015c02b00861d8c0c2402b80861a740158a7908121a4c4938a60805700f40bd84770056147c17f8043139611bc01f88d1027a09fc480855d0a4a28340e989db0116267c30d82a3152e29844468aeb0a720e342a2881104b2258c4d58052807b276c215402b808628344ed869d005600f413f803f00e2010c0e9802b007e09fc50689db0cbe11dc0bd8b050aba026c09e8a61111a14041c684350d2617bc2a2881104b22d8c4b1874b12e626ac281407194f226a44de89b3081211fc37c81e1034201c440e8a6080e32d8c4b8868c80df085c39f40618bda20440ca40559106090a021c05513b6010c37989b280ab0154531851f05fe10ba02ac0430de601544ed89b280ab074c02186f300aa276c030888904fe2984531846908b611ac04d845d0c2e2dbc14a824f0b2a153458b8b11133201d2030c0431702015401f827f0086298c53081d30a3e11dc0bd855d040a2c14480861705fe04f424c846f0a7220440bd851f08de1fcc530820513b61bcc27b839b071a014c12c89670329015602189db0f45014e3a5873305da2e42021ca61095e074c5308a1b14c6014c038804300aa2ffc1d68cf7190201846378aaf0afe17342ff884d108a32544ed8a791366298449386ef0e3e1c8414a850680c3014c322404394c212bc021405b816601fa021ce531c2637a46ea8cf703a6298c029807100aa2ffc04783ad03a2320402181f506920e1c0438d990b6612c416386230c8a00fc13f89db0a6a010453c8d8510aa08446f8805b0c0a398c52f848f05ba28c403085ff14c21bbc4bf40619112018428681df033e03ec03781fd03fe05e451c841316a50186531801100c202e42a789ad158d021e53089470bfe03ca02ac0b309ee0a7c04a832f07ee021c11480d3070a015203fc29f0c8501c60e9805314c21fec32b8a1b00fe00fc13f89db0d92132c04e807114f226f444589ed103a1be459c89c1138a24dc40b81a9123e04f427787990d622d8c3a1824d12e2039c3a785d70f2e1dfc348406180c202261c28556810f02cc14f84470dc902061d580d680ff014c322407193b626ca02dcde91baa0ce202ac0d50491014e5318053082e106428f846b1559014e531851f14c2081404589270185012609e8b04808f37541ca88551baa18ec2fb404193b622ba018c61b146900be53e85510c09009e13d817b0806178a011ca610bfe00744a18410803b298400e8699004500966ea8d991b0a21541088df106de05a45734023804a0a7c530801d14c62234007802705fe014c326845f012a0fdc0114025804a00745308699005d0096012801d14c62984505832b0bfe249c547800f0062148c4cb4025803a298434c802514c200be007802709160bfc00e8a63053a22343268b7c804b298400e8699003a298c530888d008e187c5ae8a0b0a7a04147298de9004e366427c868317fe2fac166802f062a31bc0518ccd04460c6465c82e10d9e2ba414c836501c2188c0be8dd50d42180c29a804119ee13140ee8919068608446f880491bd2375401386231b32011c6378bff17d61a0c666822319720b84367817d003a298c530888d1416041429e8b5d0c3e010467b84c5123208446f884f9059a00bc18a80a306322ba414c836501c21a843018e5303ba0d0c007817b04f6193446a89db124e17fc64082c311c6103c1e782a31cc60bc416986b915ce00942df836b1bfa37fc6c288fb038a271c4108583025101267098aeb14be01240c884da8083003c0bd827b13b6282c44689270bfe11dc50486f30f5e26fc374891d0f7a219c49d86950942010413288bf03320e342f84049990231bc0554047803a298c1da881114c21734508888d0bfe003c23b8a5707f60ff4115808105861dfc1e28625078e0bca01eca63022e1d9c296402b93922a2a013ca61003a200453140258b8e394c29a8630803b003c00e851e804700b4120853e803b2984546800f003a009c0118b3f0bbe0b7c20c875a8047008c00e80270056009201bc03d03d60692015c00f090e276c18687ed0d92266c23b83f7083e116c231827b080e1cdc55d802b09fa0be4267837f16dd00ae364800f05fe123425f40258056003c00e830d0046266c0138037081a009201bc00f08ee0bfc237817f02ee0ddc401402d808a0e2a012c00f05fe0fdc12087ed0d9211dc4ed841f08d609ec03884070e6e2aec1af834b04960b9c012402b80460074007830d0fda107c4214027803a009c152800f0056008c4cd865d009209cc062854d100500ae00e830d001d009e00e800f004e197418640278046007401380ef083e279436485f9001e021c186860b10721fb408f89bf0fea056c3e3887d10f221b4474868f0479009e007899b06190076530801d0046009c015800f124e17fc5478173030e00b42068037008e294c12684e700aa0dfc448891280ab003c0c784fd03f500b60078187000e09d43ef89270bfe2a3c0b9848b057a0bfc26589c90b3611bc529870d08ea0ab40e582bf0fb200b44ef84e308e222e41358351094e167c2cc896b0b5e1aac45588b112b9011e0078419082e1f7c0a78173124e132c4e485ff025a0ab40e582bf05121f6421482b50ea2011c49d84a70b3204f435582010ae6139c24f4047924e05cc09681cb139217fc18d8917052a22ac45683f2806f003c20c8417139222ec39686c30559) (ReplayFast.packedGroup 6 0x3164ed86f3136502ee17f86f313b626ca03bc077000a2e02010c2ff004101de05d807714c102ee5308b6e81630a1409c895e80ab24a41ee80548153048c08b80a8804b02c401240278162009a018c0c1006102d602184ec80572924011c02b004502c6015802280df010c03740ad86c2298a053c043016101fe021807e8147010c08040a180860b7204fc04305c5004602180108137282c531409980861382048c043100502260218378810f0d8453140819126298a03cc043100501de4468a6280df298c04e406b800e2d3a032c00f137a26cc37c893680bb1434145404394c2027444689270d2500ce14e851c804f188c6cc8d8509f22c8442a82111972159c0b0852b0c1a24e2010c37506a1006605c8088802b00ac0114005800a184c00a4005813a0064013855b002a0f7400d802b0132027400c84ff0a760a1401f8477000a025c183896909ce008429e84fd070229fc11387e3035600ca013c9fd14c1006600c888d14c10066531809c800b0274531804300ca1dcc00289050abe1022002c015013a298c0328763050a001451782b5027608cc29384e703de097c53080430fe6185c0f8809f11fe157c43486750892065c567868c800b298400a809d14c601943ba8773004e010c3f9861700d60fbc00c800501320b644918a0b03e2152431387c907662a54317863906ae0aa45398979019e0e8c02e8b2a8033027453180650ec60054530806b00861fcc30b83070066248c0378a61050a006412c807b046a22d40468833027a139c0f88627077202b408d86790b222d22037c24b1416009c0218b7707de005401c8003013a298c03287730eea29844918381050a07c43e4847700ba01bc38882df0146143a037c9db00de028c40b83a280df067c593899480bb04f454d403394c61d8c1c08a61050a0d0423b83dd007e204400d83290a8a20cc45a808d09ce04e4019824f047e193453f403394c61d8c45a813907020fbc1428449000214f43f1823f017613f4019873f066e0172035c015013a298c0328763050a010c3f98617128620b42af8675089211dc1ee803f0002151403d88b50236021a032c09d14c601944468a6080cb02743c68a608087019404e8a61002a0e040358285016a298c44684d90eda010c53183f1002a0e04035888d109201bc1428095016a1b4c03b89250a7a252c38884fd02720e7c387820907821334068816680ef298c44684d90c0e1122021c3dd007e029c01f84770a7a13f44a585450466010a037c1f1002901ae00a8a63060e0df4530888d09b201ac15a806f03e20052037c54315f202842f0864d0e1d01ae0008015050a02d43b98775145e112430e87e700d60f74068406b911a00541f8806b111a0df400a809905aa248c2bc862715060ccc4638a9480d7092c1dd81f107721cfa032c09d14c6282c5304027802a29d2010c0cb14c5005604e801d0dc62982006c48b00ed00265308009003a178404e84ae801300345318009139e00541ee8565007e11fc5308a0b005609ec6498acb00da0bf4446881101b218b4251807b149e01bc0134015801200345318565138a298464a8c930e9e1d544468357002a247c250401594c20034531888d0d250036010800d0026005403c8b5280c3139427180c8804f01ac032820909ce2d8a010c0090aca002401086f913b626ca010c009013a2984328847f007e1e3c4e389db14f226cc37782950042037c14b402185f600fc10e84a303020362004c02114c2002404e851f04f605ec062892712250026530800906ae00865308b2f111a220c4f48a6309ee298c4388027031e139464a8c9303da29a40648acb159a0a841e8808105d10026328817b04f600fc0158a6115962b3404d80cd07ba194423b817b01220bfc27e8a6114d23254649874f03da1d5401083590a5201842738a0b14c6147c2b1802709be27a420b830f0ab617b449580e3018e034c00480ff0912285c3ae835481a70f8c1f084fd15be2bbc202406186b20f8c494817b08ee00fc16082ff00c2298c28f88d30bda24ac40880c7032a220c448887101920e9a04dc4a30136139c4194061911a1f2403040cd8ca211dc0bd82ff007e0b0427e8a61192a324c0668021161e14a4069865102f6024427e82ff019a11dc01f835906620b24587851f0ab60c3a069ca63141622343c987c8819b19440bd827b012200fc0158a61120e128c03d80cd14c6147c04d84e70ac601940788aed0a9d0336505809a8197226413c40c987d603b2062c61b0c2e09a205fc09d017d030e4d6830f082a269205fc7a114c102c60a5833c8157240412b854081471604154409d8b26008a04dc70d071a11e4160408b89f2333465c808f016e020c045409188ee2b1a02bcd850c46015c38e408b827e0fb2043c139017603c203fc2b30606213c2ec82db061501d66f48046805700ac03a83cd005601d403f852313b622ba03fc9db005601d429183dd00fe00ec17e835f065211fc4de407f80560f7403a852114c6276c28d85110a460bf41f7830904da078427e8a6110be26f42f289b308fe1be4192827f007e03ec4718329120203dc148851480bf2464311821080bb0ee41cf805f00ba03c203ac0750b2600aa03aca6300ea2a84532407580562afc5b0817505de00ac06082fd07ba0f5a038c1eb00d1014e365850280870504490403d8626))) (q (ReplayFast.packedGroup 6 0x188c004802314c200044a385f91352184437e4001803e3204018828f1baa000427c8bff075a333465c883718de2abc0628653063236642d9800f007e188c4ed8a61115e361442a8211005e014400883dd01b2010414789db115e007c640800100622ffc1d6865309f2333465c8837063231bc55780c514c2008c6ea8d990b66361442a8623042200bc0078285007e13dc4b484e709c61394012801f190200040188bff075a194c00584f9199a32e441b831906ca03141c38a611b3216cc5748d8510aa06d472983430a6a008c23f820b0e1a33dc2518032804b0ca4012835b06ba0ba2008c0010046007c0188bff075a333465c88371ca614d4640828f18de2abc4ed88af14c213e40628653063236642d98d8510aa0844017800b06ca0e1c57481b50686009c028800f050a00fc27b8e1314be028404f8e6304ba017428b826301562c0c07d83470c5a28c402a8536801301645c080230002375427c801f00622ffc1d68ccd197220dc640864518de2abc0628653063236642d98ae900160d941c385351ca6276c530800f19ee002404e85671c26246402f81b5005e0b1c52f802701461bd400886f9061e04e40a64059803e3204000803117fe0eb4329800b09f2333465c883706320d943228c6f155e03141c380231baa394c4ed8a61001e1efc2fc8cf70012027400c85671c2602fc1b48883111e2a9c6f482970c0616941638d8503ee00bc52f80a30022030a013ca6119ee002404e802680a3007c640800100622ffc1d68653001613e46668cb9106e0c641b280c5070e29846cc85b315d2361442a81b51ca60d0c29a8023041633dc04e8009004d010600f8c81000200c45ff83ad0ca6002c27c8ccd197220dc18c8365051e31bc55780c5070e29840118dd51b3216cc57489db115e361442a81b51ca6188c108802f0686003c01f8535159a0d7c194820b19ee00ce04e80279c26297c01380a08063008c000829f0062003c27b809500b614fc30b80ca80630a7c007827d016609c437c89db1365007e0118041001e09f44ed8a61051e00cc45e80b90062145c06f801f08fe26f200fc01f001d01064ed86f3136500d627b864e8047008c142800e80472e0401189db1365009629d87a50ada01f4042819e8047276c45780231ca6298400786f90bc237a465c8cf70dbe31bc15d80b70002230c5ff813f00ce022c0678387199a20dc0048d85067601040118cf7000232e436f8c6f001e1be44618bff027e033c0458d850676394c53085e11bd20aec05b8067070e002466684d111c61074288851b05223204557856709d606cc0da80871b3214ac1f782fd00ea1c541a18df10c46394c53085e11bd214d46ea80250d72063409a8e630b7e0b9401a40419c2602b43118d9910aa06740da8075058e297c09a8dd50422009c6f88aaf1462320435b8058806b1ce41ed400194c2000401a8b7f0dee026c0408a14806b2984000811d024e03f2015c6f30fda1cda000c09d0002049c09180d28003003c00080b9008219140b6803f006a276c14b888903d20b040db851d14f21422000c041006a003c4ed8001001e09f409c8064800312a400089a8803f00fc0b681e9037206ec0ec828300ba007c071835100c204cc1ba807b0055010604e80a901a900d64ed88af00da003c06b825300e2191472986230082298400a8cb918de0aec05b809d1c2600246f48d991b0a015c028800f00ae36147298623197231bc15d80b7013a384c13e8a61006a2acc00f80a702da2ffc02c813f0f720d2459b85f3058e028c52f866d1baa2a9a028cc8101aa0f4c37c841f100e1ee45ff80bd06922abc59b805110aa06740da8075058e297c051879f00e60222036ccf70de60352020ca61111e394c020821b19ed01060208d8501ae366400a8cb90c8a31bc15d80b701c22ffc09f87b906922cdc30885db0ff6188c00780570a2e143429a809d1c2609f400480711bd2094c036810f0222043404c80df001e00fc28b850d04fa00d4149816d01ca0754141823f08fe171433c866f0242152c09982b88133320406a8dd5155e1be43798aa700a212c403a8855058e297c10880a11be228c40ef82e904621a5c06d82b880db038430885db0ff6035c129864501be143404e800f04fa298400a888f13b6033401a80e506ee08fc07389170cde1e2c39585c500da22240528b5b01c602640ec80c8819b01046c280d71b32005465c864518de0aec05b80e117fe04fc3dc8349166e003c01f862300ae145c2868535013a384c13e800900e237a464080d51baa2abc37c8aa700a212c403a8855058e297c10880a11be228c46fe8dff147e1c041db80cd1201039e01a823f003e0fe4073854b01ea038a073c377047e0b7c2a5835b06be13c443940e58a2e14344fa81b1037606e438d83510976242a071c035163a2d6c11f82df129d038600780b3097a035206fc00f05f6116458e407194c2027425740398072042403840dd89fa267206bca61013a17e406f89a681ab276c4d940a981521bbc069ca61124e2ce2068c13b1665033e6668596819b11ec14040058f7e29840028a3a8197298405d8077128e01bc07940c78de62432062c621001224f205dc0bb14c201dc06280c7018a2984065888f1116276c5ac40cb800a1262063c0c706b2224444184f70ad209041fa84510bd9031e00289271225) (q (ReplayFast.packedGroup 5 0x54c0e381d713b6001c36f8012800f000c000851f02f6007459680bd06ee04e413e894c800b010c48440038006000429240038006276c3d1400394c2000417f801d016200fc23b86f313b60a1400186c90fda0024421802b000a02bc1fb804b129615341bb82df148a001c000817a800f240401b824b04b203740314005803a0004058800508d605fc236837700f1001600e80010006156c3798617000e00244ed86f1052a00a436a80c70b3e1b2401587ed108600fc23b8285034624043aa874f03ce002c244845f0009002e17f806f0042096411e899d009a28942f4400980de000417f801d007e11dc37989db050a000c36487ed091605c425581a3037204bc30b8a3b0b22008412c823d009a03ca003c4770d921da402486668007182c037800114c200740018007006a12b4035813b049628ec05d40038002007400180af088e070a001c01519723204001800114c213e46668bff002e20dc0628aaf18de276c3d1400585fe060c240845b016a22e456f832880071bcc6f4855b0c4601bc00080151baa36140028d9910aa08446f8801d00ae298427b84f9199a394c65c8e1300221fcc4ed800b001a320417a808300060d7c00c8b791241000e5ff8017106e0c6419d800900ea0b1c52f800306be1fcc00082ff05ca121c00782b10ac20c12001c35f0076000c729806f1c26398c29a876100fe28c42978a5b0d7e167c39b801b03d603ac034400b8002007400580af088e070a005c9db00de005427b80111bd2156c31180011baa36140028d9910aa08446f8801d00ae0bfc53084f9199a394c65c8e1317fe09f40478017080220dc18c833b001201d41638a5f0a6a185400f87f300020bfc6fe883112621644182809701260e4c56080070015007e518807f1cc60b9405d856f003e121c22a8001081a00740c18147087a10fc22182e8803f092c04685310cb615a2008c9db0466156c11a8375046208dc002800105fe00740c180110b3e0084240848915be0324577822f0b120464205853b071e00ec2a2844d089e0242008c233046208dc11a80050ab6000400e801f00760044240848908a22b7c2a2401180de005465c80050002156c00e801f001a320417a8083046608d41ba8de90c4637546c28d9910aa08446f8805705fe298427c8ccd1ca6384c0168bff0fe6005c0d68837067e0c644b78a31008e0b1c29a8a5f0c2a01fc7318010803f02ec29d4019808a00e200bc3ad0d8e04fa009c01700260a1423b803f0fc625ec56a874500a50046172856906a9003e1fc82e5009d002e06887eb02d606fc0e08b4c801306740da4001802a008c4ed800f000216c400c80de8003) (ReplayFast.packedGroup 2 0x114c2000c0048afb000a001a004ca61000617fc0798005800a03040a883dd0079000e0018076800f000c4cb8a62800b000c00e85e114c1000e530806f095e000c000851f003a05ec0eb80050006000428f817b10f6007459680bd06ee))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008a40800040000008000a0000000000000100090a00008a4200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008a40800040000008000a0000000000000100090a00008a4200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008a40800040000008000a0000000000000100090a00008a4200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 50, 53, 55, 59, 77, 79, 84, 87, 100, 157, 159, 175, 202, 219, 226, 229, 231, 235, 250] 0x40008a40800040000008000a0000000000000100090a00008a4200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 25 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j15.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j18.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 39 ≠ false
    have hv : Q7.OrbitH7.ext p d 39 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j17.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 101 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j19.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
