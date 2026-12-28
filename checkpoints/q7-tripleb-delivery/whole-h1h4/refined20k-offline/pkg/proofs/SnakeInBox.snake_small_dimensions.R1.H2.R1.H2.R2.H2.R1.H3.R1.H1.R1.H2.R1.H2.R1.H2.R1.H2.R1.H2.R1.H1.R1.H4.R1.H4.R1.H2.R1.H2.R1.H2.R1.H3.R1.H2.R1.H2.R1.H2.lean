import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1c631461883)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1c22844f891) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1e635469893)) (.fork (leaf 0x2022043c841) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1e62d4598a3) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1e61dc3a873) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x2023c4748b1)) (.fork (leaf 0x1da2f4568ab) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1be36c6585b)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1328b4))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xda1ac1682b)) (.fork (leaf 0x17e2f45d89b) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x1a232462889)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1f23a4738a9)) (.fork (leaf 0x16e2a4538a3) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x19e2444788b) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x72064)) (.fork (leaf 0x1ee2dc59837) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xf21dc39867) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0x2023846f8a1)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x1ee35c5b897)) (leaf 0x1822f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 93 [94, 95, 77] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 91 [89, 123, 27] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x19e324638c3)) (.fork (leaf 0xf21a432849) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1de39c71867)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ba3646a855)) (.fork (leaf 0x13623445883) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x2023fc78881)) (.fork (leaf 0x1722d44a835) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x19e32c6384f)) (.fork (leaf 0xfa1d439865) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1f63cc71873)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1ba3546685d)) (.fork (leaf 0x13225c4a889) (leaf 0x10de14266))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xbe16c2784b)) (.fork (leaf 0x1762cc5583b) (leaf 0x18c7112ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ba3346584d)) (.fork (leaf 0xe21bc35867) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1da394668ad)) (.fork (leaf 0x1d22a452889) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x16228448889) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x19222424809)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1e2344668c9)) (.fork (leaf 0x1021e42c839) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1e22c457891) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1d2394718a5)) (.fork (leaf 0x13e26c4781f) (leaf 0x11862926c))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x1ea3946a8c5)) (leaf 0x1fe2fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 90 [92, 74, 26] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 93 [89, 85, 29] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1aa334628c3)) (.fork (leaf 0xe21a433829) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1c629451883) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1e636c698c3)) (.fork (leaf 0x110a1f) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x110a1f)) (.fork (leaf 0x1e62dc59893) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1de37c688cf)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1ea3cc71873)) (.fork (leaf 0x15a2944682d) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x16e27c4c897) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1f62f45d83b) (leaf 0x185703604)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x19e3346588b)) (.fork (leaf 0xfa1b43584d) (leaf 0xc658523e))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1f23a472869)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x19e2bc4780f) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1a233c66851)) (.fork (leaf 0x1ee1dc33837) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1622bc56891) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1e639c718c3)) (.fork (leaf 0x14227c4d81f) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0x17a2ec568ab)) (leaf 0x1822fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(conC h 7 (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 93 [94, 125, 29] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 79 [80, 77, 15] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ce35c638c3)) (.fork (leaf 0xda1ac2582b) (leaf 0x11d88a))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ba3544a855)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xb615429843) (leaf 0x20238460881)) (.fork (leaf 0x1722dc53897) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1de33c6384f)) (.fork (leaf 0xf21d432855) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xca15424845) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1622bc4782f) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1b22844c889) (leaf 0x110619430))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x2023f44087d)) (.fork (leaf 0x3e85f0bb1642a84d03a) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1da3346284d)) (.fork (leaf 0xfe1bc3582f) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x15e2b45582b) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1c23646a899)) (.fork (leaf 0x16625c49883) (leaf 0x131832))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x13e25c0f817)) (.fork (leaf 0x1722dc4c839) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ae354698c3)) (.fork (leaf 0x1021fc3783f) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1622b448831) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1da3a472865)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x1be36c6b8d3)) (leaf 0x2023045f8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 53 [54, 37, 21] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 93 [95, 89, 85, 77, 125, 29] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1c632c61883)) (.fork (leaf 0xd219c32849) (leaf 0x11a804))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1de3a4738e3)) (.fork (leaf 0x340380600a113c2704c020) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1b635c69853)) (.fork (leaf 0x18622c41803) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1762dc59893) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1a233c6588f)) (.fork (leaf 0x1e61dc39853) (leaf 0x123896))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1ee3d479873)) (.fork (leaf 0x1622b45282d) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1b634c4d85b)) (.fork (leaf 0x111195) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1622bc1882f)) (.fork (leaf 0x1f62f45d8b3) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1d236464889)) (.fork (leaf 0xfa1b435865) (leaf 0xc4581300))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x15e27c4788b) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xb215429845) (leaf 0x610a212422843084)) (.fork (leaf 0x16e29c4b837) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1a233c668c9)) (.fork (leaf 0xfe1dc39837) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1ce394718c3)) (.fork (leaf 0x11219b) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x1da394568a5)) (leaf 0x17a2ec5683d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(low h 80 [79, 78, 76, 96, 112, 16] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(bitC h 9 1 2 (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 93 [94, 89, 125] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(bitC h 12 1 2 (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1ce33c648c7)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1ce38c53867)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ea3646a895)) (.fork (leaf 0x19623c45883) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xe214427811) (leaf 0x2023e478881)) (.fork (leaf 0x16a2944a835) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1de33c6588f)) (.fork (leaf 0xea1cc32835) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1e634c59873)) (.fork (leaf 0x1622bc5382f) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1422644a889) (leaf 0x134838))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xea1cc2a853)) (.fork (leaf 0x1f62ec5589b) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1ba3446688d)) (.fork (leaf 0xde1ac3384f) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1da3345686d)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1c23646b8c9)) (.fork (leaf 0x12e25449883) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1822e45b839) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1e234466891)) (.fork (leaf 0x1021f43a86d) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ea39471865)) (.fork (leaf 0x17e27c4781f) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xee1a433827) (leaf 0x1a233c668cb)) (leaf 0x1fe2fc5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 93 [85, 77, 125] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 92 [91, 96, 28] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 19] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ca334648c5)) (.fork (leaf 0x1d21e434867) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1d239c63867)) (.fork (leaf 0x1662ac51883) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1aa34c62855)) (.fork (leaf 0x15226444809) (leaf 0x12c828))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x17a2e45a835) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1de3446784f)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1f63dc79873)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1ae27c4b893) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xda19426845)) (.fork (leaf 0x1f62fc5d89b) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1b633c658c3)) (.fork (leaf 0xda1942682d) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1722a453889) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1a224447889) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x18620c21803)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1e234467891)) (.fork (leaf 0x1021e43b869) (leaf 0x128820))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1e22c4578a9) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x1181e3)) (.fork (leaf 0x13e26c4b88f) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x1ee3cc5b8b3)) (leaf 0x17e2ec5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 90 [92, 94, 26] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 93 [95, 77, 125] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(bitC h 48 1 5 (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x19231c62889)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1d239c72869)) (.fork (leaf 0x10e1a5) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x19a2b44888d) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xe615429843) (leaf 0x87)) (.fork (leaf 0x16e2cc53897) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1be33c4784f)) (.fork (leaf 0xfa1d432835) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1f23d4798e5)) (.fork (leaf 0x15e29c4782f) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1b627c4d893) (leaf 0x11161b434))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x1be33c4f88f)) (leaf 0x3e85f0bc1762c85503a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xde19c2782f) (leaf 0x122814))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1762bc5588b) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1b23544c859)) (.fork (leaf 0x16a2644a893) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x15a29416825)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1b6354698c3)) (.fork (leaf 0x2022043f861) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1ea39462865)) (.fork (leaf 0x1822844f899) (leaf 0x11e635270))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1ea3cc728e3)) (leaf 0x2023045c8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1c631c61883)) (.fork (leaf 0xe21a433865) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1822844f821) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x12622c41803) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1e62d459893) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1e61d439853) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1da2b45582d) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1be36c4d85b)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x10960b264))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xde1ac1782b)) (.fork (leaf 0x17e2f45d83b) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1d232462889)) (.fork (leaf 0xe21b43584d) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1d239c54869)) (.fork (leaf 0x16e2bc548a7) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x19e27c4888f) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x101153) (leaf 0x79072)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xf21dc33837) (leaf 0x12781e))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xea1b432845) (leaf 0x1f636c5d89b)) (leaf 0x1fa2f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 93 [94, 95, 29] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(filled h 56 (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1ce324638c3)) (.fork (leaf 0x1d21a432849) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1b235462895)) (.fork (leaf 0x13623c45883) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x2023f478881)) (.fork (leaf 0x17a2d452895) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1be33c6588f)) (.fork (leaf 0xfa1d439835) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1f63cc59873)) (.fork (leaf 0x1622bc5388f) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1722644b889) (leaf 0x10e615266))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x1a233c2884f)) (.fork (leaf 0x1762cc4d83b) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x19a32c4684d)) (.fork (leaf 0xe21bc3582f) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1da3945686d)) (.fork (leaf 0x1d22c454889) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1b235c6a899)) (.fork (leaf 0x1a22c448889) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xba1340e80d)) (.fork (leaf 0x1822e45b8a9) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1c234466891)) (.fork (leaf 0x102a03) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1e22c457831) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1da394718a5)) (.fork (leaf 0x1be27c4d81f) (leaf 0x13783e))) (.fork (.fork (leaf 0xde1a433827) (leaf 0x1de39c678c7)) (leaf 0x1fe2fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 93 [89, 77, 29] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ca354628c3)) (.fork (leaf 0xf21a433849) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x16629c51883) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x15224444809) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1e62ec59893) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1be3446784f)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x124818))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1da2f45682d) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x133836))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x1722dc1c837)) (.fork (leaf 0x17e2ec5589b) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1b6334658c3)) (.fork (leaf 0xda1ac2682d) (leaf 0xc758723e))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1d239454869)) (.fork (leaf 0x15229c52889) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x14224447889) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xea15429815) (leaf 0x12620c09803)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1c234467891)) (.fork (leaf 0x104177) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1622bc56831) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x3c43a8730e41c630851062)) (.fork (leaf 0x14227c4b81f) (leaf 0x13683c))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1722dc5a8b3)) (leaf 0x1822fc5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 93 [95, 85, 77] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(low h 113 [114, 115, 117, 97, 81, 49] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ce35c678c7)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x1d239c728c9)) (.fork (leaf 0x1ca2b452825) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1aa3144a855)) (.fork (leaf 0x19a2444688b) (leaf 0x12e82c))) (.fork (.fork (leaf 0xb615429813) (leaf 0x85)) (.fork (leaf 0x1722dc53837) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1de37c6788f)) (.fork (leaf 0xf21d42a835) (leaf 0x12689c))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x15e2ac5388f) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1be35c6789f)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1021842f821) (leaf 0x1da3345688d)) (leaf 0x3e85f0bc1762a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1da3746684d)) (.fork (leaf 0xfe1bc3384f) (leaf 0xced96242))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1de39c678af)) (.fork (leaf 0x1762b45588b) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1b235464859)) (.fork (leaf 0x1a626c49883) (leaf 0x105603262))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x7a0d416825)) (.fork (leaf 0x1822e45a8a9) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ae35469893)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1ee35c5b877)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x1d239462865)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0x1f63cc6d8d3)) (leaf 0x2023045e8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 21] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x19a324628c3)) (.fork (leaf 0x1d21a433865) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1d239c71867)) (.fork (leaf 0x14e29451883) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1e635c69893)) (.fork (leaf 0x18624c41803) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1762dc59833) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1a233c6388f)) (.fork (leaf 0x1e61cc29833) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1f63d479873)) (.fork (leaf 0x1da2f4588ad) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1b632c4d85b)) (.fork (leaf 0x16e2644b893) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1f62f45d89b) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x19e334658c3)) (.fork (leaf 0xda1ac3282d) (leaf 0x11f80e))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ee3646b897)) (.fork (leaf 0x19e2bc4788b) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xba15429845) (leaf 0x640a813024043084)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1e2344678cd)) (.fork (leaf 0x1ee1dc39867) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1622bc568a9) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1e6394718c3)) (.fork (leaf 0x14227c4d88f) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0x1de39c578a7)) (leaf 0x1fa2f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 93 [94, 77, 125] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ae33c638c3)) (.fork (leaf 0xde1b43584b) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1ee39c53867)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1b23544a855)) (.fork (leaf 0x19626c45883) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x2a03403805109c13024010) (leaf 0x2023c470881)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x19e32c4784f)) (.fork (leaf 0xea1cc2a835) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xca15422843) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1de2fc588af) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1b22644a889) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x2023c440871)) (.fork (leaf 0x1f62ec5583b) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1da3446684d)) (.fork (leaf 0x1de1bc35867) (leaf 0x121892))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1e23bc738af)) (.fork (leaf 0x1762bc568ab) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1b235c4c859)) (.fork (leaf 0x16625449883) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xba1540e815)) (.fork (leaf 0x1722dc54839) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1a233448851)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x129822))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1822c456891) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1ca38c62865)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0x1ba36c6a8d3)) (leaf 0x1fe2fc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 40 [39, 38, 36, 56, 8, 104] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 93 [85, 125, 29] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ca354668c5)) (.fork (leaf 0x1d21a433829) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1de39c718c7)) (.fork (leaf 0x1c62cc51883) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x1922a444809) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1de33c658c7)) (.fork (leaf 0xf21d439855) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1ee3cc59873)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x10d613266))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xde19c27847)) (.fork (leaf 0x1f62fc5d83b) (leaf 0x1578fe)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x19a32c6288d)) (.fork (leaf 0x10316d) (leaf 0x120810))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1622a452889) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x16224446889) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x1322240c809)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1a233c48851)) (.fork (leaf 0x1021e434859) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1822c457891) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x13e26c4b81f) (leaf 0x11762744c))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1ba354668c5)) (leaf 0x1fe2fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 103 [101, 99, 119] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 93 [95, 125, 29] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(bitC h 53 0 1 (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1b232463889)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x11e80c))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1171a5) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x13e2444788b) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x4f01e)) (.fork (leaf 0x16e2cc53837) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xea1942a835) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x105145) (leaf 0x1f23d4798b5)) (.fork (leaf 0x17e2bc4782f) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1b627c4d88b) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xda1a432825) (leaf 0x1ea3545a895)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1021c436869) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x2023c4778e9)) (.fork (leaf 0x15e2ac4582b) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1f63746d85b)) (.fork (leaf 0x1aa2d44a893) (leaf 0x106e06262))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xde19c17827)) (.fork (leaf 0x3703e0600b91682a04c038) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1b635469893)) (.fork (leaf 0x2022043c871) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x2023e4748b9)) (.fork (leaf 0x1762d459893) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x14227c4c821) (leaf 0x11f637270))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0xb0d5a2b2)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 91 [89, 83, 27] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 85 [87, 69, 21] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 92 [90, 96, 84, 76, 124, 28] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 0 2 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x19631c61883)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x14227c48821) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1b635c698c3)) (.fork (leaf 0x20220430841) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x16a2cc51833) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xea1cc29833) (leaf 0xd259d338))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x2023c4688b1)) (.fork (leaf 0x15a2ac4682d) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1f637c6d85b)) (.fork (leaf 0x1aa2d44a815) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1f62fc5e8bb) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1b232462889)) (.fork (leaf 0xe21b435865) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1d239c64869)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x15e27c4888f) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0x7506a)) (.fork (leaf 0x17e2dc53897) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xf21dc39837) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x7a0d419825) (leaf 0x2023846c8a1)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x17e2ec4f89b)) (leaf 0x17a2ec5a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 89 [90, 81, 25] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 93 [94, 95, 125] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 18] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ae324638c3)) (.fork (leaf 0xf21a432829) (leaf 0xba56d236))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1ee39c71867)) (.fork (leaf 0x16a2a4528a3) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x19623445883) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xc214427849) (leaf 0x2023fc60881)) (.fork (leaf 0x1ea2e45a835) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1de37c678cb)) (.fork (leaf 0xfa1d439855) (leaf 0x12581a))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1f63cc69873)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1422644b889) (leaf 0x10de14426))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xde1ac2784b)) (.fork (leaf 0x1f62ec5989b) (leaf 0x18ff1862e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1da3346584d)) (.fork (leaf 0xe21bc3584f) (leaf 0xca58d240))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1da3946686d)) (.fork (leaf 0x1722c454889) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1a228448889) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1722dc5a839) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1a233464851)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1622bc48831) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1d239471865)) (.fork (leaf 0x17e27c4d81f) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xde1a433847) (leaf 0x1be35c678c7)) (leaf 0x17e2ec5783f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 90 [92, 122, 26] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 103 [101, 111, 119] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 93 [89, 77, 125] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ca334628c3)) (.fork (leaf 0x1d21c434867) (leaf 0xb6565234))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1de3a473867)) (.fork (leaf 0x15629c51883) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1e636c69893)) (.fork (leaf 0x13224444809) (leaf 0xf15db256))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1e62ec598a3) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1be3446788f)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ea3cc69873)) (.fork (leaf 0x17a2b44682d) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1ae27c4c897) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xee1cc1b833)) (.fork (leaf 0x17e2ec5989b) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x19e3346584b)) (.fork (leaf 0xfa1b43582d) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1d239464869)) (.fork (leaf 0x16e2bc53827) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x10312b) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x12223c46889) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x11620c05803)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1a233c64851)) (.fork (leaf 0x2ec3d83f0780ee1c82b036) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1e22c4578ad) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xea0f41a825) (leaf 0x1e639c718a3)) (.fork (leaf 0x14227c4b88f) (leaf 0x115623444))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x17e2ec578ab)) (leaf 0x1822fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 93 [95, 89, 77] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 1 (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(low h 59 [60, 57, 63, 43, 27, 123] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 58] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ae31c61847)) (.fork (leaf 0xde1ac2582b) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ea35462855)) (.fork (leaf 0x15a2444688b) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x5)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x19e31c4784f)) (.fork (leaf 0xf21d432835) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xca15426845) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1de2c45782f) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1b22e44c889) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x2023fc4087f)) (.fork (leaf 0x3e85e0bb1642a84d03a) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x19a3144684d)) (.fork (leaf 0xde1ac2782f) (leaf 0xce595242))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1762b4558a3) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1f23646a8c9)) (.fork (leaf 0x16626c49883) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x14227c1081f)) (.fork (leaf 0x1f22e45b839) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1021fc2f83f) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1ea3a472865)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x138840))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0x1ee3cc6b8d3)) (leaf 0x2023045e8b9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 93 [94, 89, 85, 77, 125, 29] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 92 [91, 124, 28] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xd219c32829) (leaf 0xb4561234))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1d239c718a7)) (.fork (leaf 0x1101a1) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1e635c698c3)) (.fork (leaf 0x14624c41803) (leaf 0x12b826))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1de344678c7)) (.fork (leaf 0x1e61dc39833) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1f63d4798e3)) (.fork (leaf 0x17a2c45688d) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1f636c6585b)) (.fork (leaf 0x13e2644b893) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x720dc1a833)) (.fork (leaf 0x17a2ec5983b) (leaf 0x1558fa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xda1ac3284d) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1e23a472869)) (.fork (leaf 0x16e2bc538a3) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1b235c63897)) (.fork (leaf 0x19e27c4788b) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x2402803004003004)) (.fork (leaf 0x1ee2dc53837) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1c2344678cd)) (.fork (leaf 0xee1cc33837) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x101147) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1ce394718a3)) (.fork (leaf 0x14227c4d897) (leaf 0x114621440))) (.fork (.fork (leaf 0xda19422825) (leaf 0x17e2dc578a7)) (leaf 0x1822f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 93 [94, 89, 29] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1ce35c648c7)) (.fork (leaf 0x104169) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1ee39c63867)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ea3646a855)) (.fork (leaf 0x15626c45883) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x2023e460881)) (.fork (leaf 0x1ea2d452835) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1de33c6584f)) (.fork (leaf 0x1ea1d439865) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xca13422843) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x17e2c45788f) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1722644a889) (leaf 0x1348b8))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x20238440861)) (.fork (leaf 0x1762ac4d83b) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ba3446684d)) (.fork (leaf 0xde1ac3382f) (leaf 0x121812))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1e23bc738cf)) (.fork (leaf 0x15e2b4558a3) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1b235c64859)) (.fork (leaf 0x13625449883) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0x7a0d40e815)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1e234466851)) (.fork (leaf 0x1021f43685d) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1622b454831) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1be27c4781f) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0x1b235c6a8d3)) (leaf 0x17e2dc4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 90 [82, 122, 26] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 93 [85, 77, 29] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ca354648c5)) (.fork (leaf 0x1d21a433849) (leaf 0xb8569236))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1d239c53867)) (.fork (leaf 0x1c62ac51883) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x19226444809) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x2023fc7d8df)) (.fork (leaf 0x1722d452895) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1a233c4784f)) (.fork (leaf 0xf21d439865) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1ee3cc71873)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xea1942a845)) (.fork (leaf 0x17e2ec4d83b) (leaf 0x15787e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1b633c6588b)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0xc8589310))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1d22a453889) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x14224446889) (leaf 0x130830))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x12222408809)) (.fork (leaf 0x1822e45b8b5) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1e234467851)) (.fork (leaf 0x1021e43b859) (leaf 0x1288a0))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1622bc54831) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1da3a4728e3)) (.fork (leaf 0x1be27c4d897) (leaf 0x11762726c))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1f63cc5d8b3)) (leaf 0x17e2ec5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 93 [95, 77, 29] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1a232463889)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1e23a4738c9)) (.fork (leaf 0x10f1a5) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x19a2b44680d) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xe615429813) (leaf 0x4e01c)) (.fork (leaf 0x1ee2dc598a7) (leaf 0x14d8ea))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xfa1d42a835) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x102145) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1de2bc5382f) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1be35c4f85f)) (.fork (leaf 0x17627c4d88b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xda1a432845) (leaf 0x1de33c5788f)) (leaf 0x2f85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x108a0f) (leaf 0x122894))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1de33c5786f)) (.fork (leaf 0x1762bc5582b) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1be3746d85b)) (.fork (leaf 0x1aa2644a893) (leaf 0x106605262))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xea1941a825)) (.fork (leaf 0x1f22e45a899) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x2022043e879) (leaf 0x12a824))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1762d4598a3) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1c22844f899) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x1ee3cc738e3)) (leaf 0x202304588a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 91 [89, 83, 123] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1a632c61883)) (.fork (leaf 0xf21a433865) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1c22844f821) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1b635c69893)) (.fork (leaf 0x14622c41803) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1762dc598a3) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1de344678cb)) (.fork (leaf 0xee1cc29833) (leaf 0x123816))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x17a2c4568a5) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1f636c6985b)) (.fork (leaf 0x10f195) (leaf 0x10960b414))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x1622b41882d)) (.fork (leaf 0x17a2ec5989b) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1b234464889)) (.fork (leaf 0xe21b43582d) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1be3646b897)) (.fork (leaf 0x19e2bc4888f) (leaf 0x12f82e))) (.fork (.fork (leaf 0x108153) (leaf 0x2102202402803004)) (.fork (leaf 0x17e2dc4b837) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xfe1dc39867) (leaf 0x12789e))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1ea3cc72875)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1e639c728e3)) (.fork (leaf 0x3342e84f09c1362484501a) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xea1b432825) (leaf 0x17a2d4568a5)) (leaf 0x1fa2f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 103 [104, 101, 119] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 93 [94, 89, 77] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(bitC h 40 0 3 (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 93, 13] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 18] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1d21a432829) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1ce38c63867)) (.fork (leaf 0x16a2b4528a3) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1b235462855)) (.fork (leaf 0x15623c45883) (leaf 0x12d82a))) (.fork (.fork (leaf 0xc214427811) (leaf 0x2023f460881)) (.fork (leaf 0x1ea2f45a835) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1be33c6584f)) (.fork (leaf 0xea1cc32855) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1e638c59873)) (.fork (leaf 0x1de2c4578a7) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1b22644b889) (leaf 0x10e615428))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xba16c2a853)) (.fork (leaf 0x1f62ec5983b) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1a23346284d)) (.fork (leaf 0xfe1bc35867) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1d22e454889) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1b235c6a859)) (.fork (leaf 0x340580a012223846010) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1822e45b899) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1c234466851)) (.fork (leaf 0x104a07) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1822c4568a9) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1da39471865)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1378be))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x1ee39c6b8c7)) (leaf 0x17e2dc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 90 [94, 122, 26] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 93 [89, 125, 29] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1aa334648c5)) (.fork (leaf 0xf21a433829) (leaf 0x11b806))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ee3a473867)) (.fork (leaf 0x1c629c51883) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ba35469895)) (.fork (leaf 0x19224444809) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x2023f47d8bd)) (.fork (leaf 0x17a2d459895) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1de3446788f)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x124898))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1f63dc798e3)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x16e27c4b893) (leaf 0x10c611266))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x20230440841)) (.fork (leaf 0x1f62fc5d8ab) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1b63346588b)) (.fork (leaf 0xfa1b43282d) (leaf 0xc758730c))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1622a453889) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x16224447889) (leaf 0x1005f925e))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x14620c11803)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1c234467851)) (.fork (leaf 0x106a0b) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1ea3545a875)) (.fork (leaf 0x1822c4578a9) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x10d1e3)) (.fork (leaf 0x1be2844f88f) (leaf 0x1368bc))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x17e2ec5b8b3)) (leaf 0x1822fc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 90 [89, 94, 74] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 93 [95, 85, 125] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 22 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(bitC h 48 1 0 (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ae33c63847)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1d239c728a9)) (.fork (leaf 0x3483905a0a814a28842024) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x19a2b44688b) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x7)) (.fork (leaf 0x17e2dc59897) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1de37c6784f)) (.fork (leaf 0xfa1d432855) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1de2bc558a7) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1be35c6785f)) (.fork (leaf 0x17627c4d893) (leaf 0x11161b268))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x17e2bc4f88f)) (leaf 0x3e85f0bc1762c84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ba3344684d)) (.fork (leaf 0xfe1bc3382f) (leaf 0xcf597242))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1de39c5786f)) (.fork (leaf 0x1762bc558a3) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1f23646a899)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xda19416825)) (.fork (leaf 0x1822e45a899) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ae35469853)) (.fork (leaf 0x2022043f879) (leaf 0xeadce252))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x112a23)) (.fork (leaf 0x16e2d459893) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1d239452865)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0x1d239c728e3)) (leaf 0x2023045c8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(low h 82 [81, 84, 90, 66, 114, 18] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 91 [89, 95, 75] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 87 [85, 83, 119] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ca324628c3)) (.fork (leaf 0xe21a433849) (leaf 0xb5563234))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x16629451883) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1e635c69853)) (.fork (leaf 0x18628c41803) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x10ea1b)) (.fork (leaf 0x1e62dc598a3) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1a233c6384f)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x17a2b45288d) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1ae2644b893) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xea1cc1a833)) (.fork (leaf 0x17a2ec4d83b) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1b633c668cb)) (.fork (leaf 0x1da1b435865) (leaf 0x11f88e))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1be35c69897)) (.fork (leaf 0x19e2bc4f88f) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1a233c66891)) (.fork (leaf 0xfe1dc33837) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1822c4578ad) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x1e6394718a3)) (.fork (leaf 0x1be2844f89b) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0x1622bc568ab)) (leaf 0x1822fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 93 [94, 77, 29] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1ce33c638c3)) (.fork (leaf 0xde1b43582b) (leaf 0x11d80a))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ea3746a855)) (.fork (leaf 0x1962ac45883) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x107151) (leaf 0x2023c460881)) (.fork (leaf 0x1722dc598a7) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1be33c6384f)) (.fork (leaf 0x1ea1d439835) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xca13424845) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x17e2c45782f) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1be36c6789f)) (.fork (leaf 0x1722844c889) (leaf 0x110619268))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x2023e440879)) (.fork (leaf 0x1f62ec4d83b) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1a23344684d)) (.fork (leaf 0xfe1bc3584f) (leaf 0xcd593242))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1e23bc678af)) (.fork (leaf 0x15e2b45588b) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x1c23646a8c9)) (.fork (leaf 0x13625c49883) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1f22e45b899) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1021fc3b83f) (leaf 0x1298a2))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1e22c456891) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1ca38c52865)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xee1bc33827) (leaf 0x1ea3cc6a8d3)) (leaf 0x118a2f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 91 [92, 89, 83] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 93 [77, 125, 29] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 19] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1aa33462845)) (.fork (leaf 0xe21a432849) (leaf 0xb956b236))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1de39c718a7)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ba3646a895)) (.fork (leaf 0x11e23445883) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1722d452835) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x19e32c6388f)) (.fork (leaf 0xf21d439835) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1f63cc718b3)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x10d613424))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xda1ac2684b)) (.fork (leaf 0x1762cc5589b) (leaf 0x18bf102ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ba3346588d)) (.fork (leaf 0x10616d) (leaf 0x120890))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1722a452889) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1a224446889) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x15222414809)) (.fork (leaf 0x1722dc5a899) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1c2344668c9)) (.fork (leaf 0x1021e434839) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1822c457831) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1d2394718c5)) (.fork (leaf 0x1be27c4d88f) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x1da394668c5)) (leaf 0x17e2ec5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 90 [92, 82, 26] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 93 [89, 85, 77] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 102 [101, 110, 70] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1d232463889)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x11e88c))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1f23a4738c9)) (.fork (leaf 0x15e2a4538a3) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x15e2444788b) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x5d03a)) (.fork (leaf 0x16e2cc4b837) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1ea1d432835) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x2023846f8d9)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13583a))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x1be35c4f897)) (leaf 0x1822f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xd159b244))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x2023c4778d1)) (.fork (leaf 0x1622b45588d) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1aa25449815) (leaf 0x107607262))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xee19c1b827)) (.fork (leaf 0x1101b9) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1e6354698c3)) (.fork (leaf 0x2022043c861) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xda17426845) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1822844f891) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xb155b2b4)) (leaf 0x18e31461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 91 [89, 75, 27] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(bitC h 27 1 1 (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 0 3 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2d421bbc15504290dd634c8bcf0d2d0dc61ec8b9b07b50d865a281a106c10db64ac8bf312a50da60e4821486cf0484235818486cb22f45f488ba86c7207456189fc86c312a424a435f8d021a3415a435d8e162b9c3a6435b8e162d12088c1110c6a2d021abc70b06910d5610a8319104e230a1a9cb4107aa0f74021840904210d4629c86d10d410d2e4a881c112ad0d26574874c868b04841fc43399676096403880aa86571b9c376830e865309640d48248864f25645f38956864b1f2c3e68b50864722fc5f288c2863f2d145598bf5155d0c7659d807b04b202aa18dc9d113a6081218cc8cf1192085218bc1bb0296090a18ac539119e21fa189c4cb091d0c3e4b0830e86230cf419f820286030c0449e830f92ca0852186c6c9179a1b0a184c4cb099a1d4a183c0db01ba0842182cad715921252181c8f111ea0812180c939038624f217fc3350662080a17ec33b0672080a17dcfa31f650aa61548e0c85e70aa470542ed85523822175c2a91c0d0ba61548e0484cb099469242e584ca348a170c2651a410b761328d1e85b7099468e428f851e345a16cc28f1a290b5e1478d1285ab0a3c68842d3851e343a14cc29919f10b4614c8cf6859f0a6467a42cd853233ca164c29919e10a961528c9e858f0a9464e42c5854a326a161c2a519310a5614a8c80853b0a7463842c1853a31ba14fc29f18c509f614f8c6084f3314c13c827d18890afe13c8c40857b2cd42c242b7966e0b2215ac6c917761b1a159c6470d8d0abe366862d0d3d0aae2ff860116a103460688b3c855338040008e02854f1d6c3ae875f0ec2085447288e916a10a8614586510e9d0a6e039806a853333b41148cee851f342c3298d0c84f733ec5bc8cfc84d7349c3388d2884cb346411a8d1a8017328c00582a3054a33541328c91193e32bc0058cd7196a32fa132ccc7198a321c5b88c8880170a9c15482a519420a8c64982a1190a0a7463b829b04d609ec147829904ca002c7d88faf180d002e0058c1484cb09946114299853230b2147c28f187509ee13d8c4a84d709ac62d429b853631a2154cca319650a9e65a8cc284f309e46178217186109e613c8c32854b32541168c9685470a541508c82852b0a8c152829504fa09e462a8c57189e310c6228c3f1866027461842a5853e3192151c29d18e50a86150829f0536319a150c29d18e90a7e62e800318bd0a76635822518d90a6e135829518b109ae13d826b189109ee147827b18710a3e14c828f18550a6614c829b1f5e3eb4602429b8016304a14cc26518410a56135827d188d09ae13d826b186d09ee147827b18510a3e14782951f5a3eac601429580163042147c265183d09f61358279186909ae13d826b184d09ee13d827d1f563ea4600427d8016303a13dc265183909e61358c2504f209ec7d38fa517f909ee0058c0a84f3099460c426b84d609e47d48fa717fd09e60058c0c84d7306c132cb37182d002e5998c08801300245d9800a84b700245d8800a849b00245d7800a847f00245d6800a847700245d5800a800f00245cb800a800b00145b08006846b00145af8006845b00145ae8006800700145ad8006800300045ac8002845300045ab8002844b00045aa8002842f00045a98002842b2ce459a8b4c84232cdc5998b4a840b2cd459c8b4884072ccc59b8b468403002c598800883ff002c597800883fb002c595800883f7002c591800883f32c6c00541f7962e002a0facb15001507ae589800a83bb2bf400541d79502002a0e9ca7f0015074653e800a839b270c00541cb9382002a0e4c849000d071e4238006838b211400341c39086001a0e0c83d000d06fe41d8006834720e40034195900a000a0c9c801000506463ff800283071fec00541818ff2002a0bfc7f5001505f6333800682f7199400341798cc6001a0bbc661000d05d632d800682e7196400341718cae001a0b7c619000505b630b800282d31854001415b8c26000a0acc60d0005055e2d9800682ab16c400341538b5e001a0a8c5ad000d053e2d58006826716a4003412b8b4e001a094c5a5000d049e2d18006824b168400341238aea000a08bc573000503ee2b8800281f315bc00140f78ada000a079c569000503962b2800681b3158c00340cb8ac2001a064c55f000d031e2ae80068187156c00340c18ab2001a05fc557000d02ee2aa80068173154c00340b18a56000a051c527000502862928002813f1484001409d8a3e000a04bc0070a3a001204ac0070a360012049c0070a320012048c0070a2e0012047c0070a2a0012046c0070a260012045c0030a1e0002044c0030a1a0002043c0030a160002034c0030a120002033c0030a0e0002032c0030a0a0002031c0090a06002a02fc4f100110176277800880b70ed4004405985ae001202bc2d500090156169800480a70b3c0024051859a0012027c29f0001013614c800080930a54004404582560012021c129000901060938004807f048c002403d81ee000201ac093000900ce0478004805f0234002402d81120012015c087000900a60318000804f017c002402580b60012011c059000900860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080150005004600080130005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x121c249443992c6257c21c830e89c712a425f84e288b70894042845a81fb08a40a1811b01f9163612b810f03cd162e09e83c88a230e542884587872a2b0c28844ab8d9a12aa228c22500e201aa1d8c587076211422c3c97b07051616112808500d50f2e0d882810296093a085cb410816042a0a0c2290282047407e400980120f2a150c28105410c4e1898b4489e313c45a14583848a2e0c124457f8fda002453c89bd163d125624a8b4486e30dc45a04099845a02622bcc4951689123e2478b44892f125c5a24577800e1ff22bac001101515ce4ff8b40849b093457f4571800a212a276c25b09d902ae0558b3a8adf08b42da45678006159a2b6c23b13890f561ea8b408ad708a407e43b784760eda2b4c2350cd11596112806a815f02bc59d40a7814e2cea054c0a9167502b60568b3a87bb0f745a043d987b22d021ebc3d716810f6e1ed8b40825b08d409640618006018221ec43d1685158e114861e852f001c14b456194062d022afca051681157612d8b188ab72abc5a2455995662d122abc009163d15565558b448aa727ec5a04541956a2d1229ecab1168914ce5568b44819f033c59e453189222d12297c5f3167914b611285768a5717b459e45298bea2cf227ac5ef1679105600484f4881f103c20a8b4e8a4f08a4381864b0c3d0b3e3698a5b0d390b165a08a6108c6110214fc2cf058a338c6728cdb19b232d459d80e3198a332c65c8ca3053d0b161628cb51972328c14f45258336148e140824e884b3aec2128ebc8a430bbc17a820286cf2d14573870b08e90d8e6ad86d51ab9009e1b18b408047009c011836681a7034c59e451f842e21442a685308a3b2cec07080a885671b34159451b92e225dc5a84519887a2d0a26ec4dd18a1109e2138f768a2f109c7ba42c5858a3342268c4d118f9130e2618c8a8a2b20744d08938896b069c25a451383ca2dec0f445118736143e40e8940864339c41908e72896b089419a84b48a1b36a43b18daa8a172d0c226846d0879142675d89671d79141e6d487691b5514163ef85430d9106663718199042a001410845039bce0a2c6f245019b6e36a45ca8daa89ff39c44688e7289fb04841ff44fb8622126227cc46b09e10c8e4618323106e0ff227bc31909260852279cac1157a2d42278c43d173d13be4b1895f16a113ae47988f709d30c4c5a244e7967602bc5b280aa89c723cc55844e18b3a0d2226fc53710f50a2e14587eb16790f2612f8244854706f40dd8202853316742f6429587922d12147c6510d7d09ee10b853084cb19243ae8750801709ec26f8265051e0a7468482990016328c14a8cab196a32f2005ccb5054632fc669800b19d5137e1358d3284f735146a184df04f634d226fc29d1a0a0b6417282d184d634c214ec2d109be0b14669829d0546330226fcce9058a333c6628cc719ce336c5b98cd8858b0a7465a8cbc853f09e4653429d84f20a546564279858a137c270829d053e137413c44e189a231fa26fc4c3191913766268551189d136e6f980071be9136671680051c5d135e4298e3c89ab135459e8ee707623ba226acee713763ba2269c4d316823d1c5328f4889a73d1c21b8f48884f109c7b984731ee1109e2138b44858f3e4c12d8f94854b3e6c0048f9c85470a5465882a509860a8c6484295858e134c268829489a7130c64744d198f22cec03e8c7a899b387c41b8e20899319443ec87548987321c2cf8c8886bb19443ec835c896b01d4035425d9baa09746eb44af90362502255c6470d89124e40b8882891721f4441853903460852243c99f133a2d42242c75f0eba0c62241cb3d0b2217bc0a9875288273cac2098f2c88ff1b0c23c80e5042911f659e812b02aa17ba23cc6bf02e21b0a23bc7e70c961afa23acb4515562fbc5594473895611c62318b4088df124c5a24463958e12bc5a2445f833a067c101445d8362052c140824288b7067c03544598812102c1084455888e114c5a7445193762cf2227c81d132a23ec5618938824f2cf42f881270bd911162538498888327f45a0436992b60da44a8421b8436084221fc07b014d10ee7958a391e5907364ba89790429060e0c181cd16a110e636e8b5083c7078c5b581e6886f113c5a1410b82160dc221acb43087a2e8a217cb410816042c1ed442d842a0014183442b8dde1bb45a8442990aa0812213cf7115963dca212c96d12d60852211c76f16a1108651d8a3f16a1107e1c08aaa879726c41e544039ac235da10fcda9043e36aa1fac9af13210fce2c8875287e3205c10a43eb92b62efc4aa40d581aa2cf21f3c83514ea0d921c2c95b178225620adc15b07090f2e3f683ca847f3d6c11f8f5c87c72e44122436982560da206bc0d716790f8610a881712810f7e5578bdb15690f4e74a8ea687a33bcc11d8ef4879b3df41e643cf975212521d6c3ad1f0d0f361d68f8487972c1c58f43c9892e2e3c24743c7904e25621b0cb4509960d821d2caf107490f1633687d1077b1b3c36343bb8d9e1b4c5a843b99e56103479643b5918a2eec46143b390f62fa443c43ad9f0209347c143ab8e2a1c4c10243a995ce0e96328874c870324341c043a3919a296c43e439f920a0d24574834b0ea605cc10a439182ae08521c6c7110e1e08121c4c64b04090e1e0da8242870b056434c4381921608121bfc6bf179e1b021bec8cb119a)) (q (ReplayFast.packedGroup 6 0x2d42075ccdb19b203ac07882108e57158c1024729842a0c3c413895c8e4f1d845a847259d663b0a391c06d0ac91c86142871b828a090a38cc0c3017213d238bc82712b6071c46247038e061c561878956870f0a041c3470d8632085441388c48e072f042ca868e8de3206443f447f88fe0b9c5a1447f968a06a429884a9168220743758b45035209642c182451686052c338847e818f1a64063869e8dd7298418a447f968a14c42548b4114c2207414a8af508fe167c228860c88ff1bac4db8be3070625544d0896112ca11fc44146eb92ae0c3c3668645056911fe448889308fd1ba65e3869a8dcf17b426a83ad0b5e0b441e682a4880b10145a746e38182036427a45c9904e0ed217dc2fb0b911b6e3af8214850f0a1c5a740a585021174124860d014a161235bc28116791ad61c18ba08d5f19ac33782048d5b36246ce46ab90fa2f7443f46a98afa14b2353c54f07cd0dde59e859d12ae0d2c1bb852e8d4b1d7c3a946958b02250a349c53704091a463af85950ea51a3659e89b50d191a3e1878215104e256a346cb3d0b3a153c2954689872a0e0a343c44102ee157a342c53504f51a0e322875d0ea91a060be81750ea9032643d80c9110519fe180830f0b020f8221acb43027a2d0c22684348cfb2d140d4867b895a14c225fc25504e60922238c4bf08e1145656a85148cf3032c34b4669840a197c13d4667837206dc30646658c6229542a946498c921d52331c7c30c1319b43de446988da11a445d447386321dac304446f95862d1423981a108dd19860d781ad0c19197e33c86770409197609c82028cb7203c41085748cb329bc36986c28caf09fc1274655917622fc0df847e8c8f19d433982048c8714dc13d463d806210fa31bc20308be18da31dc1050c7304742b54637820a04bc2b546358afa2b5430f46238252054c297461f903a17c230ec215063220a446241c58ac20714220461b9392272c102461984b2066c12746178406117c07e4615946a28dc10a443f967609a421f4613837206dc1014611967609a403880a68237046c2b54187830e062c108460f8b6e14b2306c2f705f2080a305c9cd139e0812304c37d0eca0c622fac9cd0be720b42ba45f1932a24e22f7cb3b015e2db405445b19e1a3c72176cf011dbe0bb22d6cebf1d9916ae74d8eb08b533a6c75645a79cee3a32161c2c31cc116967268e6089b7393473344d789b6135a2d1cdaf1b8916266d78dca8a070b6c6cc44e59b0a366226ecd851b3d0b4e1698d76833306646a844d99a723542269c1991a95133669c8d4a85d30b5c2818e7885af0b0c26c8e628587133416182d705d2385a266c4cd1c9d0b0e26982c30b5a3772269c47b0b56371a23dc32f0b5236c2197c2db0b4e366a16dc2db0b4a361a16dc2d30b4635e2169c29b05b6358a14dc19905a63532135c22500220bf414d4199859209ac69d406b844a01cc0d9806a832f1b6c0cb819884b71f3412d899f14ce2b4c58c42fb95ee162215fc47b065d0aee27282ba84f309e466582bf09a63382164c27905920bec666442789ba109a11fc23f0b6117b626e85b08bd73c9c79c45e99e523cda2f3cf271e6d17967838f188bc73c1c78b45e19dae130a2efceb71d91177675c8ec68bb73adc76345d99d2a3aa22ebce6d1d0517567378e828ba739b474245d19cde3a122e7c2eb1cb10aa66e882a88b9b374c15445cb9b4e36ea2e2cda51b7516d66d38dbc85cb35fc6c8400b801635ba16cc00b1ad909e616c827919510b666528cba854b3e2415242d19f123e3a14ec29d1aa90b0614e8d5280170a740058d58853f0b0469e429d8b6a0b4417282d9053e0a7468345b5858235022d9c2c11a7d0a967c682a4875b3dfc1d644279ede109a2d8cf6d084d145e7b585168b5f3da428b423f9e8a08fa26ecf43047d135679f84dc89a33cf426844c39dca130a179cee305e50f4677083d109aa3bb21e8c3d11df1140e72f84d9899a392a175ce1d05d50b8670d82e085bb386416e44d79c2a0b5a266c2e909ae136470984cd1c45136626c8e3089af135c71f42a99bc60aa216acde105a90b366ef82cc89b7376c16142e98b5a0ba426d8dd90a0637a226dc4db1bed16b66e185ab9b5a16a66cb85a79b0616966ba85a39abe0b6e6a482d384d634da164ccdf057d09ae269826b05b60b4c67f8cdd059109ae1358d2a89a7332417dcca5196d09f661f827c858f30f413e42a585f60a941638f98854b0a947d042fb85f6134c1638f9689a70a947cf423f847e3d642698f4e847f08fc7b144dd89ba3d5c2698f4c89bb08fc7b044d189a23d542698f4a89a308fc7af44c38986135477844c387a23bf2179c2f309aa3bba179c3d11df50bb617684d51dd50bb61e88ef685d70bac17684cd1c550bb626c8e3885d7135c72342e185c20bac2668e2885d7136471b42e189ae391216ec2dd05c2133471342e189b238d216ec4d71c850b5e16b82dd099a389216ec4d91c650b5e26b8e4085530aa416b85031be10b5e26d8dfe85ab0bcc16a85031bdd0b5626d8dfc859b0bb416685031bd90b3626d8dfa85870bac16185031bd50b0e26d8df885830b04170829f1a060b5a160c26b1a5d0afe15f82dd05aa0b3468042bf84d634b213ec2c309861344160827d057e13722d0cf5108da3d4a2c7c9cf0c561c042b144938eb61d7c3b0875d042a) (q (ReplayFast.packedGroup 6 0xb822e7c7690b9d0b062d082c0853f168414f419984fa16840cc429d8b420a7216bc5a10ed209f416b42c384fa16843b482c28a07168413e8502865f168413e832e85d309f42d0876905d23a32269c27d0b42134a411c27d0b4211ec6e242d38b4209f4169429b8b4209f414d42c98b4209f416442798b4209f413c42db8b4209f416d8d9e85cb002c17245ed858e17b211fc2c7047d135616384d48bcb3bfc2f245e39dfe178a179c76b05e5130e3b58ed90985208677f8f0290373bfc78244cf96760e3c0554291899e119c1d782910829047e08f856a901f052c0a68202901b02b45b180aa901720bc3c0480992762f7449e480791fe2404102480595ce0176561805c90071a845e4869a9003153c53a88ba8fff36a41178daa8ffb2d143858ae90aa91fee57487f98b2a25522c1c2590b051fde57386510ea91fd63ef86c88497051413f824a8fe73cac3988f2c8fe30a0412447ef84fa168414d836308051fb64d489908f9301ec03e89388f6f2cec0548b6b01591e7e25e87c88eeb0c847328e491ca11cfe25481a903c51cee3a78bd50e990b664268851040900b612c85828017168416c873b1a8e063c016800a8e770b04005418f831e34d22d0ccfb022233f2163c5a1168509f613e853b058d00b614f829c805700b401580aa80bf0fe41fd805f080900c659d825f0062029a1a7c359069e029a398ca5514a6085238bcb3b0c7a1df2332c66516811bc62de854904f51b9e40688250ae91a9666d80e319b116e64098440838716e42de82048347070c0d1895a8bf72ba457a8496837f071c0df895a8b0f02fc06584f481eb2cec1ce80f50155027e04f809d0a5514be29780bb0a5511fe2c886a488c720d4517443794c610da1baca610c660dd221bc437168105ce0b986c087d717ec2fc8b50874704cc398436b84be04f4123425d850a2cf20e5c6cd0c8a1b220c0c3190de208520a7c6cd014b191415a406d86321cfa02ec9c70ab501260248b4300da1dd41c1847f04b20bc438d80a5167a153c4da83e7097e0e641c782450492052c21982830c1a1144105820707f20ffc41b8405076a233c2c3404980da0e0c5a182e713421dac17884ff0d1214243b48e491cba0e641c78e990eea162c69a8eab0b423cec23f8eff1ae63b2c7448dc11b2a2ba47bd814f15922b0c6c08b411e16097412c87b708e2160c1228249053e351c0a58431053a353c1b1860d001635a46b2845100e20b946be8d7b0b3e144c6c68d890ea61e141d480491b4236743b885b51b720c641548dcd0b9e0b542eb82e107a639542ed8e690bc239fc2f18e931d463acc7618ed305e63c1478986e71eca1e4402e840507ba207c0a9414f88fe01b41c18b430d121dd412c8ae905ce268417882450296183422880710b3e1d4c3c2814f0f3e0c6436885390a8e159c355877b074606045308a6714f213bc5a0836b0396255a1b5c75303022d443b08773034e144a0a9c73b110501b60368b4305e103c657283ea8103233c3bb406d96861dd438b847f04b2118c1b5871b048a09240a58671086618344db8281167a153c1f3815300da0a0459e854f136e1b3415a865308a2167c105808109ea0ffc078833880db0d5418c80030da214e41da8567056a20dc301865307fa02ac03684588fd7132c24c47e5810a01aa3f1c6cd0c5a0abc5da86a08adf11c42b740f181e21162231c25916820dac38d858b048a09240a58671050218343f18ac508c615ba3f1cb3d0a9e08944db87e316822984366862f056a1a740ba85370c1615823f1c15306aa0c6436885390ace180c19c456f88a201c40f781e482a72cf42a789b7026611f40a985930ade17f419c47e188862d3a2c3cb410b0e2984561881d061e1b34317855302ea09643f2471b84fe1c6a38bcb4305e211fc3ba87e1168609641b589b715d2101c1228249029619c4306871717761f8a3f2c2b50ce209123f1c9b708a201c42cf80c50f0a13d459e83550c0602aa3f0c2590b05054e094815309e91f5e36682148fa72ba43e6c59d12a11f2603d8792826704cc09284f48e2f1f2457484070e2d1f2e6d4876d1b55121625b84ec87e70c6424283f284f332d413c43c387860ffa3e4c4790a9e2cf41408ae90f291ef629d80a68f770c6435547b99ca23992012c0ab004a029a0c7cd5b031e357238bc6550e2e151c10a43eb861e0fac193882b0b2608523dbccfd022233ea3dac9650b26255a3d9cf0f1e3d1ec63b882148f4701dc22c42b9903e2ccc15c4741851e19443a0479f861e250440b82150b2a053c3a947999b0236223cbc6450d8e05e43ab47958c8a1d540bc86c68f27043c0f04791895212623c4cda90ee236aa0e6cebb039a3af20a7c157029e24f23c3c10f07b51e163a981730e991e0e4a0815112711e0640885748eff09dc1448404836306c40d982028efb06940d382028133020c04c477b917e2f8c46047798a8a22fa3bbc53914d21aaa3bacb43034a069c30646e79e360ee42f38f231e661b9a3b7c30701591dae76d89a11db91da6707881f1c21101e2ca895702ae1d4a202c40708091d964ad812b12a11d8e40e8a068e8f098c12a8b4e8e8b14ec05446218c42158a3a1cae90b3a13840b987528e8302fc36347278eb61c9a39fc21509ee205c39dcbb511011cce2a78b3c8e6311f449e46498eba19220fbc17f03ee) (ReplayFast.packedGroup 6 0x87c6ca4a0f883608b43984a0b9b6a36042724a098c5624422c4c5890599281e084841c93cb20744f24a05968a23ec4724a03821e10722d6c5ad1cb928067bc8af51ef5140674388f71d1108be6d18500845708bc11582108237041c08d49ff9ae206ac6b949fd968a129c199853093f32d14199849087b30f745bd83d8905320a44fc49fb88320eaa32ec86f1e4504fe09f865c8b47168c23d49f98a9a23020f3c4a903cd27de140813d04be093a4fac10901f9086e651821a93e723ac7344787968211343c349ef872a0e0a4f2c9951281278603e807b1275276e0a18147062127665a0821105620d4a4e2cb3b01ba27123b4c2cd1b663722360c17b0d810b363b482cc88f71da423d42d58ed20b522e6c7690b990aa63b482a885af1da416b42c38ed20b0a174c76905d1275e5a084a707b927565a08203020e2d0422c83708947128c27649c5967600dc2f7458f8c96163a430c90510c1195e12b865693872d1456488f30ab527065a28b0d120a15524dfcb41021a102c1ed47999b6e140428687989087091c1f18842923f000c22c44f7863213dc29c86aa82a30544492891f1075107625e81e08837106c20e8210915f151c45749bd8f2e2f043ca49bb904e25841c249b98a9e1f7c23c48dd9ce22374739485d883a217244ac0c7112a1a7a346c68d0fce2cf24d8c965024a255a4d5c7e70ca21d624d3cac3107d268e350899b976a1a7a4cbc6d10569264e3da868e8f831f043e38b509307151c36886c290bb106c42e45e38bc61332193c30f1236165419349818b3214aa04cc077013125ee366869c92f3019c043866b0c52192c4b54705824221aa380c7010e0a08124bbc28b049115a6316875d0d9a15a24bac28b0fb20ca24b8c64f0ac525be5a2890f0aa91da66eb826f1ba90a763b4829d12da353a14ec29d1ad125b66ad8d5d1712351a4b5c60b0e5525a65a08633103a154c5fb8440929b095c09e85248c0717f4301821482df045c0b782049297067408f41df9716077a43cc59d10f12526416854b040925162ce852e868b132c1a24573968215cc5ef8560928716dc2dd8204831306340c48b4e927b25445f58952926b0514127492b84be0f8e1f18246922b153c48a46578336195a13fc28b04fe1d4a01ac0350a123b02494c6cd0c5e1a7a493c07b03c1246e18782151056256a48bc259048924563f3828e8b9723ec2e549139b5208ac6d545cb958617922dac5cb0b6a36a46d58da1172a3652488cb41158a1102484c99511f6264247cc2590352093a40dc1b50fe112562388ac3092917965a2853317b215020a0c1090281178e6628ca304f116862d085e48987130c2f242dd8986178a166c2cd05b90b061608d688ed30a746b545e590361792175c81b1e290b86170876905d6396a476c2e11cad23ae1708e5485e73b54179426f84de2cea405c2590efa092208ac259028a195a07fc0ff02292016426880a8dfb20145a245f5921617d2307c6fd0afa183a31dc12f0c7523a65a182e689fb132c27e487196760e5418e426b801a09aa20cc53710e1104e7958f2d0826106237dc6fb0c4e19cc2b142bd80fa0af226cc4d709b1226e37b889a91cf26dc4d4838291cb2b2429e48e395d214f246dcac316892366305855a80bb2d144798ae500b9235e76982f291ab14ec05648c78516090a459c64b116522fe4798ae912ad22d64798b44916718ac2b148af8da21b12456cad30ab922ae06580bb0d91188631f8620914f06d43f548a184b2079244fc6f910c1226e2be887491332cf40698b6701a920862d085e287a33b0401ac8211d9e0f42017c02f006a07923ebc6d10fad225e3848707040922560bd82148133007c00e8017043202622d6ce71174a39ca176c5ad05d910a642b842891272cf44d7852a8ee316543b887518ea62f2c3a8413b826e04ec101480d901a2cea077c40501d203bc22c488f88b200ce0f0803303cd22366ca850d059336746d9421b967632d4164416b806e062c0b54099860e026210cc2190435222619984ad0931014e1fc805307fd18f659d83950c7a2cea443cb410c5e110243ec6cd0c8a1b1a24acb450996068424a48798a5e1e141bb48778b361c441a44875920e166c29645079b5236ac283877316a121ce5a084bd05620d4a06fc0df01c2103c18347e188921f82280cdb90a0236546ce47cb8f961e2410a441988322d3a438c66f0a3d0e463c2875307222552437c81b1e2521b603d844e90d711ac1fc486988d60ffa433c5c30b8208120dfc1bf076917c603d807d0be118e60a1863890cb04442a9486393522542430cae9156d217e3ed874c8abf157c5a0407d80fa2cea42ec731000608422afc5731792157a425c11d07f1212608481e0908f15ac1f283da908b09a40f045b99682081430585b89063081418d883110aa15d2421c28b0ea92106336869e907f271c5728ab6822b045409c856a907b13fc73d4337872a0cdc35a483b910603240e38214907326843db4833814e00bc054404183c201040f2482581be03845a7476b820219d608a856a89232d142538490859309e416486a51989178625487ea8b6716ec33a854b0c85109e53788cd0ef50b1e16384268b431dac2f042ed9dfe1dac17644d1858e13421e8c76b07a1135e2d085b288f71da426b42dd8ed20b7213ec5a104fa11ec6e542e18ed2)))) (q (q (ReplayFast.packedGroup 6 0x2c5a3b9c77304992dbe0198210813f2cf43ed809e96db00ec1cb80a88f9f1f3c3aa4b6b8b3a1d4a5b4c77d126928165a28b0d140911b62368b4296cf097c1e481ab10852d2617c8b4896cb39fc2ec4b6388f6140c28685a296c320741744b5f903a21ea442c81d1109299672e84ff14c91ffe4298b228f131e243ff819696bb0e3c1d3838296b70e3c2024b59895206a429849578b3a255a370c30f0dc213ba5abc70b0ab5224e12b877d04891cce399889294db182c2f241278f1e049a25cc4b914d916462c8875696ab255c5f1895487eb2c341fa4b4985ee2d22593c319164d2d4e3ec86f30db111de59e854f136a26043468477128516160d082f90b0a18325a6c8cf0ef62d2e05c888096930a8c1e44b478b2e14aa59fc1a111111a9e4da86a696732b545314801906a26d44004b37904a145259ac50d0b112cce2a7812693031f7c33b865f12862602531c58114c52cc623e813310112cbe3c1883b128115ee4b2857b10112cb60b9875487eb16fc1fa4b2b9d820bca495c13d12552ca64768e688b0b0c4409741b983721612593c54711812c9613884a28db319143ae86d88d2b259434a4b2386321c342a3877a964304f44bc472b8cbe1caa535c4a514d52c7e5e08756963b04e433d4b1b8c8a1d524a5c13912952c66151825f049d0a3e32f82050a9a1f641474b178de61b6c39642d188e22b0c29842a585a20a92430cb0d1586218205dc0bb04291b663ab8bc10d051b5e66d860319b109ee36b86d916a1027e59e859d136a027c13d4ab197c61fe20f4c1e90ac904c612f813115612c5613c84cc962739a4588ce7f14552c3e18884e895ff0a8c1274afd895a01ec0f24a6b893e2092528c4c114d522360988a508a2b02bc05485ef00fa145226ecd811b121374446456d890e15b257dc0e3015511ee6c0832f0b46284c23d493f977a24fa57cc96512b1065e0cb8d5a826f04dc4394af79e5621747964a1f8a861b0a4bcc1a9122d1736045870f12f105060d2814085c3173417042a985520b822e7c5cd0b9d0eb615485ce85a30eb416845d9943e1762579ca1f1d4928ae50f8ea285830b04515429d853a28aa16acdcf05a928966b38a24844f089c59d4a8d932a26dc4d0838293ef23cc1a0849090e70674546482f939220ba2f9c8f10be518860da89f68b97172c5a2401b803e006c4394115833604522d9c66b0c410ade42885b282df20dc15b40b1816205ba576c3950a292bae19989ee95bf26543f64ad98e12166c3ec83a48277097c09d4ad7835e01c40f04aa38a7e1a12097c0710b0903ae66d8cd9025e03aa113c231044e20945514ad386660e5435a485f8b3a217a567c4a90a61116e7618eab1d6501d603a845a90471f6c29746a98b361aa2037c07f00dd195e098865688f7208c23d4abd95e21f6455e411b82360c42565cdb30b110b367558eae84fb09f4166479389521e4a563c40309b92b06578859d0fce2af6328873a945b39f4516413b8276148a55ac50d1b652ace10181b1023d2abe5a083dd16ee0f5a250c45709422aba558c285049d2abe1cc827109d904be0028602823704bc08d4aad85d63c8a129c253049d28067388e7311ba280241ec83d14592aae7328a88954f09dc552c77d049d2a8e2678b4e911b223410f8db281db03b40774a999b9a0b5254bcf2b08363cb20f3c10f03cd2a566b28a24951b041408f4197832e3572544ce7b14592a1e0d681af04052a1629d803b10f507a60f781e89507100c6c54517880613921e6c51707990c2e1858e489503394c7324a0b9cf628b474f422b845600143e5488d9b1636544468d9d141529fe75783d08b1b372416644b38806362c6ce406f80de159210ec19b096608742c64a5184ae06a45284a7d861e1c3410a831917c629ee40b857094ef1f640a747a38f6e2cec01b87a3101929ce40e8ac30f0529c6366862f0d3909ee4a182050a9609ea08dc1b70235193612c85248c1f193437d450195a62b3c5a84321840a0b5e2cc860e85870b0c16b850106423922174c2e9168129b61cc84ec94d7127c2bc4a698e821852532c5a50a011bd637a86f70409298e4b2880894bb2f2c3614a59821215aa2b1c64b0ac50f661ec8b4094ab26d44c947f992ca1fe251ccd471471294e0d5870b048a095a528c285049d28e62698a389497153413d4a4991de1c0a522c273049d17ce40a85f2948706b433d49a791e6269a51cc363080528de3c18318905f20544178574929704144a54a33902a17d2115cda9045636aa33dc1050ad502ee05d80cb0d8504b65a283330cf5046608c812c82e705e40b94a3185861402500c8d3042927fe41a89fe892f2d1424d84c1092d27fe4da859d15e224f22d7c5af07991fbe102882d0769169e4ff8ca30fdd140628085a684fb328c4ff827c8bb314042ec43d38a020f4a0cccca303310b0e65189ff0585140e65189ff0a050cbe65189ff065d134e65184d29047328c4ff882285a7328c4ff82d28537328c14d4279994609e2201c9ff08050b6e4ff8ca305b50b964ff82e4801727fc0058d7f1b250eb650083ac879b28041e64a2d8a023a42515c9ff1af928964ff8d7a943f14047494a1d86321dea50dc9b50a9622ea50cc2290621285e5a28497172614c236dc75d0db52856083856a85d3043c25483d485af27fc2808ca305ae169c2d682e89427) (q (ReplayFast.packedGroup 6 0x2f544e68195052a2bd45e94bd590a617ca5e9c59d136a25425e7c99910bd2dce479813d16822f4c59e8bcf06822e5440e85bb0cae1e940d4829505a22bd442f830302da2dca5e9cb3b01ca2f3e4798b44972b10dc5ca4aa5968a0a8c298491194c224420c5c257154901862268a12808f0be417f40238316011c06e8037004601821c5c3a707160e0a5cdc6510d951f1e17c87c68e3b2854101464f8c9e25c438e87548f3f2cec38b879e8ef3233c3bc4b97932a2d7a5c3cb4305e124ee49d807d014d264659d825901551e0616c8780922324445a0485b8356090a15cc2b9131e106215cc90513520ae45a1885b1322028453a89a9106a22ec17842b992fe10620b7c54d07cd013602682b902dd2ac62ca896515d223cc55888be92a72d04108845912a52dee323869896c32d0c235843c959f207c5b043f192822e6c1f848e1935e238255acb41089a042a418cb3b060e20c4108479f84d21e7a205cb41137e2e642054157959e2d12095c15702561d3a553c08d01260c3c479893a89c712a42718b448ddb055409585288d6f08142a48668819f15442a786b7019d0b061608d5b053a0a7c69a8b871ab90cb6468832c868723dc1a145e1872e2e5a065c6ed019507a60d981e8865f0cbc13e425184a22a9a0d0c1a10bc10b4e1698ab4962f019c58b4a7385a629ca5b8cb7b16892c9e0478b2696db025c5b8498193022cf2501c9a914051d9e0fd876682fb05d40be440b88162d0256fc8ef15bd29465288b4496af2db459d48dd91ba2cf2592c3a116491aa647a86a8963f29445a2455985ee2d0a299c2e716850f3e5a283cf091d115e5a2855917e614ca1efc3df16890cee19d8b5684e309c422b4805963e1d522aeca670ab914a62948b3c833f23fc402412f833e04ba16bc8f505ad2f361cd83b0883f01a40458b4515ca107a04fc09f04092dfe29d80a685e70bcc2848ec0953b06ac57a8a9d091d22ae4558214938327045a241a3834608523e6caf10f991f2e3eb82b48e571f2c5a2463f968a2a1c09646258c7e18943954b3f88022dfc1fe4aaf87961832501c9b70705254e1588aae83bf043c25e81df140507262658b3e81df07244a94079968201e422c83d881db06c429140e781de03b4073845886d70a2c1b54bc98ca60ff25e2cb3b10e209643be80bd049d2f0e0888405968210141b84b6984b22da23fec7fd16892efe29580e30bed2ef63368928976b2d1458689050ffb238c5fc87fc9767182c5a24bb18dfe2ebe562855a96af01cc0dc41c7968a2b9c5ab41c18382071c45e4bad88c2119c412472390261c8a493c259095a06a44934bab835212b4020499995ea2ba4247403993322cec01c80dd015129ce55a858c907726545a08ac314c22794539883a922318cc488483180f22032391c905106101fe03f8722956f2b143058ab6975301cc406483f958a20fa5d3c6ff040a182c315872a907f241441f48e1909e242222bc3a108ad237e42784f6854f238446f82a6974b36246d187988233084410c81188c83019c3204ab58436135c6a78a951b160b6c55a827c97472d0c17b4ba1968a12a42984b9f8fb61d0a5cec94b0c192e6e092812b10112e5e4d08395165d2e565a1846b0a312cd616c85f2865f0cbc59a484580e221125becb3d198e1a942694a65968211643c341419686050430647678ece11ca509cb4308d610f24cdce4914c923f61dd866d11fa1f044cd48fd8cda0eec5be463591fa18d21cdc39b1675255e4d6895693831c2c2aa47f1968a2b944e04589834e160a242c1ab0b05115e22b848489bb0ccc4b7424d89e6093223dc25903361fc2201ccb516762cf466386a508f509f610d84d71a9e2a54266840309ba3604197827d142616225c9c80f0c992e4629c880281d7244c07547158f0a1c524b4c9691681238639388e1054d2e3e5308b5e8817043420583d6971b01c40574adf909e2b7a5c5c2b7040912e6224826d09712116087884494db2d1418d8a6c97130adc4168896962f0c6c4b84aff8c5a2c5a3e3c28515fd10561e985da85270a4c20a469f898a20920c3c135030e06120bec17d163e1a022aec7c70ab90a1e3e186330d3d09d613a8286970b160458b4b8391de2b344b189e48d971f5c3654b818da21a7248ec91d1246054a443cac90cfd20ee40e8ac316be20ec29b860b110d2df63e086a08597258c1654b7b950e2b3a5bccaf10ff125a656a89688e8f1d1c1274969968229844b44abf968a1bfc56487ca94db2b9423a49f5833a27d2294c529178613d222fc20308be27d249fcb45158629b2472cb4114c218a44e7802691c72d1438588e290d30484434455d933e1572165c95f061e14e416542bb968a1bfc47242b985760ae22aecb03157e157226fc85709bd226e2e0889a849b09345a846ef8cfe0c3c49f432186060c820a3c1470ddd18ee0d6863a8abf03841db44d59e761352215c4710abd0b2e215869a835f06bc22842bb85760b2a5bbc17502fa1d3a164c2c90b1923763ed829891a720dc4a848618e16182c43048959682024c04b862f112a154a377c143040515b631c831081cb051414288f881971bbc21580cb01ca13bc2b6480593a220123e5c53d17f614ca2e9ce5d0bae174c7388e7311ba39a446988eb0f962dd66d982d496e705642204b1391d62c4a320c6410c4a25aa5b8c08f0c62) (ReplayFast.packedGroup 6 0x21c04587130c4918263ec86088d8725044d0893a8ceb01cc2b2465780fa21b2327c13d14a518f6236846b0cda1b0a30cc39916b50fd642783f48c2b26a441689508ad336846db45638c8a15a2291ce5d09fe2aaa1e7cb45036a0f3a14ccb3d0fce0a62290cd5b1aba1b7c3728b5089db19b436544dd96860bc2258cb4305e112462ce89ad0695115e10a86db0b2a1d62222c111020a1a62217c7db0b3a1e1220fc4710739105e50d861a879f2d1426583ce88232c3c5a2440588e212a439543ed80f6281a081c1030ce90e96385885e873b2bd45748578869b23cc47b8156823f042408f433794c2154a198c7c306e9037e06f8411082e209205dc9b901750bf659e87df0b7e1cca17ac6af0ac50ba63198b7a85632f4434b41d39176074c4614273936e26bc1c140338212005454384a9006509c659e89b511b904a63aa81290e99091e5a1813d0a1508b65a182e6842f2cf42a7847c84171d5c54e874e840f0e543de41df8efa245a0ebc537171d07060eb848683671b4429f86c48363150c368830c82772cf42a789b50fce167427a402d835200b2091c2a3093101e613184ec80d7209c49e405f85161f641234031886e11b421e400d979e00c42dd8b3d16760e5402f800d168a04f401882170b8616ec59e8b3b0f5e1ff4487868905ee2f1202fcb41089a042c00d883080b7148c1e581b30c1900c60068b450f4a1e6c3d7803115d2016c3fe83810452192c3a6859f096a183202dc13d02b22d04178850b001a2d140188bcf0f4a1e6c3d58b3b072a09c402d8b3b072a2d04226810b1062007c15889d900f212c44068bad0a31016e5748b3d08ee153c4da859d000220b448586c312ba1d4c3cf858703821b6a018c0310b7e253459e4031801a1e943d781df00622cec12f82250b6e2cf41e5860c806304ec5a0844d16760e54178800d168a2f3c0ac87a50f561ebc09e822d1676097c178800d168a016c19a80310c1616dc5578b3c80630cc419a8b3b072a2f3c5a08ab500622f3c0ac879b0f5604f42a789b510a60be45e94031967a00c44ea807880b72cec1ca825f05e200340918bcf02b21e943cd87ab0f5e04f434488e710a60bdc17c81b10a46093c59e82730b6e153c09d8bd3087a2d04039806b08d209c4406820b040e20dc02d805e845b115c2388ac5085e195c5a0801f045a142c4188b3d136a26e43ff41df9676097c0068b450f4a1ebc09e807b0c9a18f430c894b0336077c59e82ff168216dc306860b0ade115a09dc9531689003600681b509962222006c13d001a04f410b85bb0b862cf459d8aeb05ee2f12006c00d0b6e170459e8b3b15d60bdc17c8bc4801b04ec00687a50f562cec1748205105a204c16c85750bea0d0433e42ef8d220c62174c5631166044449342ad95ea2ba41e7413b979e04f45a08ab5089a129c32b801f1676097c138813b15a616fc17782f5167a0a8c418824f073a0a2413b877f080a275c083834d00fe148209dcb41094e2f3c2268657045a05643d2879b0f5604f42858853137a2c8c09d89b715d5003659d800d0c4206d42658b3d079e16ec2db860b16820ccc222400d8f4a1e6c1748b8704be05643d2879b0f5604f4156813d001a11b421e82f90352114c223825f027a093c14482fd00f617042e1860b14a220941ca899085fb2bac17b8bc4855b2d0428589bd02760be415642e9967a16fc2dd85b70b3a2b4c1ca82f706660be442982a31332239c2a7885f0f0a120c32583190fdd04ee5a084a7179e113432b822d027a142c4d4884f1645003609d800d001e183209dc8530f3605643d287ab137a097c15685c10b8626a430581a9137a2c8c04683cf15ea1e5409d42ad90a62bac17b8333136e0a8c59189990d2204ee3b88afc824705643d2879b0f562cec0918b450276048c5a28b3b02b21e943cd87ab0b7e17042e18b3d0c420e942ca82e905fa048c5a287ab0f361e940ac8b3b0b7e2cf4310884f086a0ab217ec2fd168104ee569839505ee0ccc42982f9092229d44738801168205bc59e86210276186c1d2859515e219444de8741042a18544158a2e85fb2bc43288a7514d2118a156c3a50b2a0ab2174c3a50b2a186c5a0843510a60ab64d48a75137a2c8a091cb3b072a0cdc5a08123089a04f415681bb142a041c1f68370855b2cec12f8123066e2d0409e82e9055a1e7c17e800d0c190bf617e8203054609ac12784450b3e082c55e42e996821134174433782462cec3d287af066e271c0918b3b0f4a1eac3d785c10b8620fc493811112e21c8c4334337938e2b9409e8ad309ba0bdc17c86a70d122f1459e41238f4a1ebc4d38ae516762f5459d825f0f4a1e6c3d587af027a1fc44b7841f08ae15543448123066e0e5417b82f9136e1a9c3cf816f167a0814076864e934f269c5a04bd5889a056409e89d113a610f44a1846d167a156417c828f0277089456c81b102752756158834d106100c659d8031101a036c4ea4bab80f62eaa5e9cb41089a142c4ea822d0ca92f3e59d8037072a10fa5b9cb45066612465a282a30921254e3058ac508ad1e563ca86910e19056609e8159089a284a446c3951061195e085895282b32dcc5a087af0ffa056419f863b0c1905660ac888d1679056609e8b41172a20745b986570f4a06a41688bd316822f540ac8bce97ab11044e7816d052a2bd442f4bd39286))) (q (ReplayFast.packedGroup 6 0x3cec2684083967a020c06d80d68f8b1f1445647c7909a17d22abc9b30aad1dd65a0845907b1141636885048edf2c443ba8902843f087c3b4461591de19fa27dc4c709822d3a273ca6112521f5c5c88214891b26fc4ec40af89ce02bc457853b16bd0fb64c18d8117490f765a28a8702590ac63eb82150a720ac219bc33716810ec603e88ae8487256c59d89b713522a344f78940824b19b453b403d89522cec485882d12da2cf4173884d0bea067c0008089007a2cec485882d15d221340008333072a280c4a887650b3e0be4151826b0c1a203c09283b100020be4151884d105a0ccc453839514061be45a989b104850ec618c83b4824b09641f6403d9022022c548803d04b204941ee87c6807b2ac44b68b3d15d20c641da803d101e0cfc1d8815287bb017c0a7866d12f10496338892f028a053c53b8976807b0c640928a8d0912123417c84fb0632185401e8bcd02a50496441894100621894187403d89120dbc01e8319086e1aac29d8315061e049440480050edd00f628c846d108e189453e803d081a0fec02683dc8edf01f43b749b185160ed436c831892db26d43e9492f837a203a309c00f0c2603f23e6c9b50f99136e72984da918302e443f481385160922180c08d13620c0224fc4c1093e12623b1c7db128917d640985f48e6f0d8c58a85168e432c4448185ad1cc91bd64978e988dc304f412b824e8cef2cec12c8b8c8b1f19dc2c7443f9686183207bcb430c1903ce59d8395087d016607b80f313ad015e02c80568437086c54a8a2512da133228dc59d1391081e03d82068a232b1c3b4858d082f087c5044317952a063c13c428f8b262be20b9ca610ec505be4b1827b0dc103ee1478b43144e288442982f1082e271c5a1851b168a0bdc17c82a3051e28a4510872102de03ec30d854d0e6e0dfa0b7ca21144e2d0c1788853138e2d1417b82f90a360a8c3908625051e28a45118bf702de0c4418b845d051604a43aa859b14fa186c2a6817282df271c5a28b4305ee0be415182f1051e14c4238859b0c3605bc4a388e7129e144459d4417967a166420b42e994c20ba228dc28f0b362d0c5108a2705e2214c147861b0a9a230446485950de9103e28d87d680af103c02b855e851f0a3c59e8a27144626d449e49c9936a24f2147cb43138e2d145148a23139628844e482f7145628b4145828505020a3c3a64a2d945a051440782250e3928b647c8b3a94572d0c4e38b4510a60b9c1788a2b044a0cfc30d816f179a075a515cb4505ee203c4bc8b3a9437133428b42e98a6e0ba2483c81d132a220a372c9070dc91bf64d486fc9413365428b49d78fb21d320c3c46b030d27561ed8b9907ad1bde57a84cb0ded26ae59a820485932a0c164427984f22a54512896d162925be4d3879492970d8c541477f85ca1dfa0ccc9a70331240e7408a2a91db3a0457945d99d0217622e8c8ed0ba123ae4768e6a905723ac2e842d59b6a0b522c6cdb50b190b061608d8c8f030b046c7400b8582002a14ec29d1b191cae14e8d8e8b4f0a7400544d98b4e362a10dc21b09b1135e10d84d684f309e426c46f58cda252a35bc82b168919063958b4485eb1bd417a428f8e121c1c147408b81161e02197c9430d6d0b4e169832e82871c3c320410182860402466c8cd168519ee0de824e8b4b16945a14139827219ea391c11d0e4518560a581028bab240c30a419d8baa2d1208fc19d023d24464888b40907f0b9c5a146f797622d12312c08d164d01464e786248067003c019404d80a20132354c6f70d51046e5a2811b0e550b6e59e8cc70d4a0b6a3f6c84f0fd90ba63e182e88eff16d43bf42a9907e37044b78d8f05522a6423d89828eff1dfc15449a784f2135a4c1cd950a1a15a24b8c59d15e226aa043c6f3010e19cc3138b1692df002c6c785b480eb0cd403a48af934202aa3e8ca75115d07ee3e881fa92bb29d44c182b3042904964798215061e2a9c0928954808b01140f149538632054a4a5ca750fb22e6a38eca75051d0f5609f871c80ab01541ea4219803e005c12c821900ee066c2894823967a250c41148e1968a23cc57483de822716fc58688e082030404089856a92771f5c33687c30fc6085429c8351122b1a6c088843707a913b6048808d0fb2194427648dd8b3a26b44a848cd889a04d428c48bb886e112c44148b397522cea37ec84f164516962358518883b01ec20e44e1921e2d1217ac2050c4e0bd214ccb450df223cc37e4201951228b42d685a483ff1f9c32584e083fb2cf44d6829883f708040ff81fd03f61b3c3e0857687630e6c1d8486d95ca2ec234eca6103010ac6158869c8f9f2d0c09a8b608847108c3e7837c90c701d4306483f853a086c26b483186362d12415cae9071a1552400c983179622ba3ffc06900ca298429b8b7a84df09bc3e182488ffb2d0c17342bb968a23cc15d47f1868223cc29847ef8a9e1f9c239479f8efa11423cdcae916d51e661428b688f2b351c1b186ca8eff2e9454c47678f323684399c64d1b291ad61cd86b48e57184c274425384ee094a233c46108ce2d3a272ca3909c91c8e32987d90d7d1c4e5048b408dcb20d443145d5895215e22e8c5d10baa16b473445f794ea2452266c21b099911ce2ce89b50bed108e46688cb0ece108c23946df85ee0be454346cb9a9e2a52362cb3d12862d1c102462580ce) (q (ReplayFast.packedGroup 6 0x59c2fc816115ea2bbc56e865310d620dc46181d306fa121c3e241d1804e03cc0638b3d136a1f6c2ce8ad50f8618cc04184f5103a298433c814703a21f6c56a86f3061107461aa885281e72d1457482ba80a7194c02940c790a6031c173808314c2207431987c315aa0c540a38b5309ee0d54187869d1342280c29d88f7067e0cf417c86c303aa1ac2063c85303a2207409a8b9501e6031c57540f3932a2a1407941d1872a0ccc5018ad5004e1bcc3e18633103a29843ff82e705f20bdc18a8083028e0d542568a870c7e25dc2fd87f10afa2ada0b2c9ff16790526578864905dd009e17886f3004e2cf40a48853004e2cf43ed859d136a1bcc04182710a521ea42db878d0b7605945748ac516122c0c5cf85f50c1611fc1f987530d8a0d543bd87610c56161c15589a314ae074411b856082cb0be417b83dc82930b5c0a485bb01060b9c0b2860b03fe26aa0b2c853168a207456a8b3d0fb61bcc0b28135172a07d4318830883eb2cf44da859d0fb614a406c86f302ce2bd41aa8b3911ee0a520b2c81d15aa1f6c4da86f3050e18cc530830881b303640b24167967a16744da847f07e60d540b2c7190d5505260418270804f1bcc1738027168a2ba44e188530106273c4e688f3103a2c0c5848ac515d211ac3798149026a08dc372816708d62ba45628b09160623cc4e689cf029204d4372881d0de61f640b28ab1072a11ac09a86e511e6207457483190d56220c29d892116aa166c30585350d1e280c12f834e82cf059c31885530fb21a020b3c8f31672273c4e6881d158a0c64355877b0a76059c29a87d9040a1aec43b4167861e09a436141658c6205f42a941498f8618cc53087ff040a166c354857d0595009e40e802708d623340a48aa11221052601387cf088e0bdc09a8853172a0be4235829302ce059431d86610d620c44298807114d602ba063c395066618ec30688b3016e06ba013c8530f8618cc0138ad505ce298440e8315028e26944d98be316a60c3c0368215063207d42b88a47149a23f2013c2e70f8618cc530802702922ce433689bb018e2d4c10a4287903a2b5453086330f860c540a38286861316743a1875d02fa0c242a9819d0cc10a1e53086330f8602743ed8355018e19e43d48472829329840418ad50f8618cc3ff83030ce60a1c063814716a6085418c88270d6622f20a3c0951709009e530881d01062b5431987c30de6214c17c82f7062a198431f84ad055a1fc45848b0315422ac4381802702e6051c4bb8a4f02ea169449884231175051e2fa87c30c661ffc5308149028e0a1c063822506aa05c44b545239ca2148c74f46798a7219e2348cadd0d211c7e04a8354836f166c4a840fd836e03f2372c43708791ae65ba86bc88cb110c232843c896f14d443f43a1889212dc1d080788897112c21b86b884eb09d43a340df852204d423588690a32114c06f45778f7e15da35ece491cba13fc58946b9932a237a358ca870c72080a33dccb516f9196e2298b24803f32d45b14017803e007400b888d167517be72e8b290bdd15b67298e651079131e27f8a30831b36ac3b68da8830f02340478a0082bb29840ae408381062d0c09a87c30c662984420415f861e26c20aec173004e1034434413196860512041c09d168a020c485890d0ad9020e04187c30c6619b435889a28107153c04e865b16762cf42a884c7051a020c5a1812108d6061c098818d16762d0c14880530a321314229815f02ba2cda32dcb45138e21b22f7c4ff1621164630588e08adb1ae42a68ba6898f02742638b4485971ea44bb82cb16a9131e57486ff0d7a1ae42a685470db2163c43b845707020b64305865b174d08de5a1846b119903060608b4a813b02745a18660830b2d0c0dd8237028a0a1433d843e82c31d7c2c841438ec62cf2098c46b026a0612077caf10b361b9205cc43716c1027604e863314c21f0c42040a3861e23b204ec81d168611ac41f87cf086e214c0a188cd01722b5404e881d168611ac41f87cf086e214c0a188cd01722b5407d80a3099613ac1a2886916720582051c8531676028c2fa89cf06422cf409840a38e3e2d0c40e846b107e1f3c21b88530286114c22388cd01722cec0b3816501de15b431c8b3d091e183414984c100e22094057409d88821a1c315830f136226ac051809d0142147a0b0c8370e6219941878215063215c20a1c0c1118103be21b8ad5103a154c37987db177205f4077830f13320d042b681630d8502e65a18b3b02c21f0c530863305e202e43ff87c3072a0ccc56a8a03055a17bc4fe803d13ee1c0c5b684c70afa26ac32381428bdf18cc53087c3103a2b5422084c7855a2b54256812d0fe2182c381857d16d905860b0888881df1f6c2ce842f08fe085440c882701de154a0b0cb430f9e114c223813516760e5426084c70a9e2cf4412880d00e6183408e856b02c2058c2f749b18afa23d4404456d85f215b238fc6f30fb21ae438f880492ef023c04b8afe92530c142ca830892072b1c10f420184023a7a18bcd4f062d19265788648820b296c34d40fd820a03f2420c6b1108123b64138570914f0ccc25388a6915b2a24476488791e6221a149c4c7075e0a4a3b7cb290edd1c8672887208643152c19040bf95062b1a05cc0bf01721a5a390c8eb0e4113e65a28807157d134618d8366879b13e45a140d7879a) (ReplayFast.packedGroup 6 0x3cc59e829316860b2c21b8075000e2d0415f8adf046e226c17887c3167a0bdc1b9837b009600f443386470452189c21f869900e214ec05680b3035d012e59e804b000e2dc45a04293850a001c5a0823700ea213c47482cb01022d0c21b8449088611ac59e829311360bc43e189a911de0aec574803d0c8e0abc38140f3968a2c3407942cb968611ac21e8144857f2d0c0038b4100ea2c3417b82f906f62dc215dcb3d06f20dec06884971049099e27788be831f20d43e64187831e1b2a091ceaf030e282a031c279031e018a073c5370ef6037e01886aa8197074c15240c79e1e099a03ac00700ea048c0638b430229031e2ce86f3136a23a415d85a510a6020406388f315922e7c5748a630e51031e15f8b4111d208dc0638b091606032a063cb41046e0aec2d288e910a602042ce87db0de626d43e18b450f5a037c06380e715ea23dc4c942bf81e62d0c5a082bb0b4a23a4429808105f20bdc3ed86f305460afc47b80e6857f16744da871515ea067215dcb4302890a5e72e84ff0bad048e59e8b43050a0bdc17c8b68813b0d2c10a40759686045403a8b430de6001c5a0823701e6129c19985fb052e1f6c23f82f705f2048c04e8aa4852f001c5a0807501e62cf40914165905a1f4a0aece490a4501d60038b4111d205745818b09046e05940658007168208dc558807501390a462d88f30851b0bac2f4428785d63c9213ac86f0bd1099e4378f24849b3ad476242439d66177a11fceb31d89088e2d385c484430b942e241f58b4e16d2005c00b0b69076e7b285ec83ab3d9411f41d39eca16ba0e8cf670bd907267b3823e83833d9c2d741b980fa14b20d6cb0d168906660498300828f02340a3418989a22d120b7c95f02dd061603282e881170224045417393aa2d020b8c2df168504060d68100827306b409c41678ede17ba0adc21b09b102762ce8ae905ae2b2447987c312da2d54416892d0c8e25dc04e40cb85ae26d447986ff0f862e7c57487db0b3a0fcc1d2847f0ea61d8439485450a72032c2b382ab14b61aac0ad82d882cb2cf45a1828505f20bdc5b441239686051423282f705f20e842358333094e0a4c0c2812316ba130413a4075968627d403a860c82bb001c5a089f9168a2d0c36f413182ca0ffa090c259040d046e19a87e481fb0d8c53940e7968206a45d040df8c5a1d744d181710ead031e5a081a9033902764da87c30b3a1f6c4e4806b105a085438c88230b0e189c350409b83522e82041c83707f5001e0038b4280c7066454a405d8e961d245aa402987a61772011c82d0045009e3bc870c800f001c59e802705e2018a013c2f1010623cc0038b3d136a00a4173813508d61b9440e82d715aa009c4298a33046e017416b854b010a0c8202ec05d106e2cfc3828ae90f6a199437b80610c15017659e82d7103a04d423586e515aa017434382b70c15021630587128107001c59e802908d6009c5a2834509fa20dc09a8b4510a626d423586e5103a2b5417c82f70cce046c2758665051e0c64041802280c720d453a808300ad017659e89b500460c642c986ed06d9015e4da83648053001c59e80270f8618cc3ff8ad505ae0bc44da80290c3620d40b989ab0df6020c508836480530b5c3e186330ffe015c23582d715aa1f0c31987ff09fa01741e0840d077e05cc3058029142d017640e82d715aa1f0c31987ff14c21104305805d13b60f340b3405d8cce0c4a02bcb450c160572014c9db1425008e4da88c2800f020c013813101362d1437f805d000e027417c82f7024226dc4da8899010a18da003c007106e009c098809b168a1bfc02e809d05ee048417c802306de2034014863680470bc4098809b168a1bfc02e88531186233c0e9802708d604d43728519046e0a44479881d15aa031c59c83550cca21a457a84c5140a0aec1218b5d16122c0c06f84ee800f009c098809b168a1bfc02e809d026a11ac28c8453088e0b9c37282f105ee214c11b8023052223cc40e8ad5051a2cfc3828ae90cca131450282bb0bc22c24581800700c60e9c5ae8057101a01f41ac802910120d0c4b38347076e0afc196400788a623cc0c48455084e001c133829709de088c110841b0a2a09344ce8a8481bf001c22a409d826a11ac28c8453088e0a4434f80de813704c401382f9051a0bc4073809d01fa1834188808503720f9c4db89b51406026c06940e790a614cc0988135172a11ac01384fd00460a4440e8ad50c660c540b38a0f03ae0cdc4d084a101ce1e8a098c1c9038211ac278813083832d1431987c30ffe009c37f805d02ba182c11282f905ee117c17b82f9004e2d1437f88f30c661f0c3ff8a61103a2b5447285530b7208942be86170e5a2bb40ea81db15d207743de82bb0d2e0ecc58486cf03810576479863315aa1bdc0ae41c983920b9c31987c30ffe009c0b341c992d2009c4fa858482cf2b5423584fd09960484530881d10a6199c17c82f7062a13ac0b3833306222ce43098731078621920b3c63315aa11ac27e84cb14c22074189849902ba0f0430586650392057a0b2caf511a62cfa0b0c7bd06e9008e09a828d0045031e439886280c321441aa8319096d009e178802701e6031c0b2802701e6031c59e89b50fb6167456a86f308d6074409a881d05ce1b94429808309ea03640b08135167a1f6c379863102fa01842a9416186aa))))) (q (q (q (ReplayFast.packedGroup 6 0x27cc3dc856d9d5622b417584b70ad9164623d8d9480132b8453c80088aff01f45bf41bf904e06fa234cae905021f9c37c859108d2192c15a86d108ad11a63f389af0a9e05942ce820503861bc45df88d48107020c234424d95d21b641d983fa806b3a642d5824d11ae168401a852289471f5c10a8175056912662ce8ae90e510b1e3f9857e852327342d842878c6629844ca881d0b1a1bba06bc287093217ac25182c7054a0a4406b445f9e3616da01cca970072117a2f4cd350e6d178e56582b88bbf26a452445dd8da2287a2edc28b04dd140e59e8cc70d4a140a21dc1c1093a128c21d8f1b0f6517666e087691a8e133425940e18f02260c21a847b0bc503562a8854f01c20352240c62d12f5114e29c888481930324377423f9172114a091ce990e421ee474c8725047e048c0e64401890210022e2c5390da21ba42c645b98b4e2d021f9cb15043d008e3f3854f07e6008a0cbc1970d2214822daccc712de351c5be85b48b6f2d0478583b903a916d61b184b28b671a0c12c88128b172cf44d78b328a7f06ac3d3858a83fb2cf40fe81ff0385007e6ca8d471a6a007a0d9c6d1036614fc52e45af812e024c04787e70989106e53085af083516c6530860b0b5f1abc29b8a708837106c10245a78c6a10a22c8cae90921163629c8b808a2b265430a42c985921ee226cc415036e0722140c7e7029d06d614081b5070e09bc33887e2877b1a544a942cf8faa0ef215cc82b0a290a9e3ae8259108503be3288ae913520ae453a883501de1f4418d84d885432b0459e875f0b2a0ecc150885a820b1be41d987e70b3a26b43cd8491073e1d6c3b082a70fae150c29c85670c020aac0828bc7059d16164b78d471a6a0d8c58a84b28aff1c942b6c8d703ab20840ea45619d5e14a2003cb43028a001c2c48917034a1832294c23f0a5110a647d88e5085220ea2a0c0ef05720c6a11bc0c7077208da29ac7d70a6714e42b34417968a2ba420b4529965609d228ac4150e421452256c1d11d5e0a9459584ac80970a3402544c183a21304152425784ae04f4122427585ba075632e827503a9149e48088ff0e390e4e46b8a0b0a4d032e757872510420f4459580c7019508de14681d5893a075411b40cb81960ee41c945279d5e0f44261852281970a340654523955a17ac0ed82a503a6127425183910f65032e0ed849d01950a4679783910521145639281c88a23235c287c65d0939002e056800a89fb0b0400544f18f02002a056c0ad0f010c5e18b87808043043400e801908b2008210fc0bf043e28242c642f380660842175c5090e490b3617582cd1d5e0bca26cc369145d068e3b281a289a3397454084d08403136c100422f8a1208ba19ace5d066913562558bb7056505be18786dd02dd134627f88ac898f13fc17544c58db6085432287588393235c26185e703a212b4152404b893a072402544c183821ecc25144b79d56090a0adc0bf068d03f626b80630e5607d40ad85cf153220ac1e980fd0e4112b632e849d03810afe6c082bf0435008600c801d004102b626b80ad05750c5e4b789a7062d128e79a84d483ab3ccc0ea41c99e66072224ecf3309a912667888f1e892f394c47541d19e7607420edcf3b03b50b1e79d82c68487176412143d387a6090a239cb650bb508be2ec85dc82b7056c1174435950608ba175ca891d410b0e16182ea87f710d41fd42ef85de2d0a1acc80306b10afe23982be88ff0bc45a14345868a2d12089c11316790b6e16d8b3d198e1a940ad418580d20612239c0631295119e170829688cb1dfc14b445f9e5a2bdc4ef878288a722dc35f4449968a2ae456d854088831f1c5c543df968a242c4e683de88371c042d94417968a1be45d74293968a2b2437c8292881f216451942658d9e1b4c207406380c60aea08ec11d034a2c720ddc1bd037603da0bbc1b515e206ac132859b033e0b7c18d820502ee149a1fdcb43089a04f421e846d0df90f065a283c10aa9015e416805687cf055432588aa879b2d1456188e087872d1457289c7158623cc1ef43c197f214f21dfcac30a1d0ede3538b3c876716543af8750874312742608498872710ec5a04261969e11541c9826109450e461dc8f08859b0b34126437d8eda1ec2195c32b09dd0dd6491857486db04240d2856a82cb26d44858164813b2ba41c0809501390b5616a81b68537081444b864b1009026e04d8b448233241457489568043008436a81188437360469a821b1b120a6c6c083630a210d960d4812c86b324544d1434f82561fea082c3bb020a2d420ffc70f03fd0d0e6a38342811723c4045434796ea105c16a4345958616421a1cd3506c6286a045c82d01150cd62b68e9e865b29d4328837e823f052c08f4321819e0dfa184cae30afd0a1e788828686030eec15a42ef88aa119c21e42bf857e0d8c48142eb9cba131a174c2750bd610ec78d4095812a023457483810b2a101c5f1839085cb194453a854f0fce0dfa16fcae914ea20d4328831b145d0b2e41a8a750c4a214a15fcd951b3a1da43c485108577135c3ca4293968a2ba414942af968a2ba44e1429391e614f2070c0e11679009e4da8026846f074c15241b78d7a1c920c3cae9036d044e4d6894481670aac10a40ad830e086a03ac4710a61012e0e082a4800f001c5a080751686012c08982f705f20dec5b8404b80ea) (ReplayFast.packedGroup 6 0x214c1888689072a239c3388ae90df201240df828b0fce09bc1248b3d04c609545ae847b075e0ecc3eb84e71786268a01fc84f02960534188839511ce19c437e8215063211b40018539076a0bdc218860d020a20dc497807f1682129c22c89d907fa00fc1b8402b800e028c3ec802b065a15345a280870a4e2b2427c81c70f5e1aa418d402b805607dc7658f1b01462d140038d471a6a0a7c1b186cb09e21e0472e850d1d5609d472484ff05221d9c2e785d7054e028c0fb802b04ea392472e80071a8e34d414f83630d961e045a282910ece14340aa8cc705422dd427f84f10b9e175c7658f1b07220ee415487c304b20582154cf0b0b5632d406542a79d320cc4149850916823c2c3d7841507720754354841911ae090c3928cc70d7a0a845ba429985322002150c7330b09055657486f91686001c0b282b701760e04114841b03fd02ee4da859d024a19b43ec834b16aa0a8433687d902aa131414c80ba85431fbc4a1864b0a0a115a14cc0310b890a4657481250cda1f6437c8b3d0d1a05942a789b51286192c282845710a61c7a13acb4305cd083e34687af052500ae0fb8ecb000e028c0928b451a8e34d414f83630d9613c43c08e5d0a1a3aac13a8b45014608e41208b43029605340fb839505fe214c219860d07060e4411280730cea1ef401580b7015500ae59e8165065e009401581ff08b2084c10783fe84eb3a6455882930a1228043d786a904ea2d0c17342759c920cc420c8243198e2c5421a85cf0bae105422f88d70e4a1af45ba8cb505b5090e4798ab1024a19b40b289b509320e2428241f781462d14586829283871be457483b306321bf41da80310915032e16d8b3d15961ccc28140a3800e351c69a829f06c61b2c278850d1b82038454c82e1052e028c1728b3d198e05d40e181f703863b2c72e8dc1000e351c69a836301c22a6428680a305ca2cf4663817516522d14573829f0d9613c417082970df23aac0658b4305cd032e72484ff0f7222b412181eb019507de7658e5d1652001c1728b3d1d5607dc72484ff0f7222b412180cb106a19445a28ae70df22d0c165827505420abc1538a0d063208541878a7a84eb117408d860c83ef2d0c17340cb9d320a642848a0b1e16032a0f5c835000e194433887d11686052c0a682e5167a29d41ca85b105fe280c42983b30c3a23142b18a3d14820acc3f188cb0fd20c920e1c0a3168a2b9c37c8ac90a820c7a0bacdc10ed216442c2410594c21714240818081473c6c0038d471a6a0d8c070829f0d9613c46e08a9905c20a5c72e850d1d5605d474c8509020a3b2c20a80a30ce205ec72486bd09fe1c9446b84c30a460f4412c8eaf099a0f8c5058d950591028e75581750a123a640038d471a6a0d8c070829f0d9613c46e08a9905c20a5c20a81051d962d1437c82af15620a440518b4305cd028e35e872511ae117c4f189e713da158c2e2831901460852070c29f0d960382059cb3d02761f9c2a7859d136a0a0432c8b550e520d2c4af89630da21c644008a79016607dc0f5869a820b0a4c5a286f9055e23cc5648ae912fa262c4c786a9020a19c4357817b032609d41de41059d5605d42848e991686001c6a38d35053e0d8c3658b4502320aa46e087810df20abc65a84cd086a2a6414b84150526263c3548b07160223cc574829107723c6c72e850d05ce392435e84ff0832182c78585291d5e282c3dc876905b611ec0824175968605d417b82f903bd046659e868d0232059433581c284eb1914153417582ea3c2c1ca8b4505220ee45a18f1b1b821be40038d471a6a0a7c1b186cb09e21e0472e850d0ce205340a582ff10a60b9c17b860d1c92089403984ff075a175c16386a5023636544c18a9913e60b5c0038d471a6a0a7c1b186cb09e239241d68e5d09fe175c1ca8eab168a24142348cc7196a29cc5b187b909a2266c25b82eb059a09d216bcecb070616ac3b48585198e033440542c7968a2cf408c87e711e6012208cc90515d22cf409d868d02ca1f9c08c828109220f9c0e14175968605d417b82f903bd05ee5a182e682eb2d142e68ae90df22d0c0a6817510a605ec17b41759686001c3388b3d02760a0442982f702e90a466e080071a8e34d414f83630d961e045a08b4305ce133421a8a9909e239241d68e5d09fe175c53088531e123c6c5a28eab0522214c5a182e705ee0be41638b4515d22d042e686f902f6077a163cb4515d22d0453086f9167a04ec3f3859d136a16bc4798ab101b21262148ce990b4e2ac440e85090d7a3b2c18a8029058d05ee1ca87c714c219c40a5880f0b8a0bfc112811b14060a4410283b30a9a0d520bac395136a153c5308671101e171403983550bfa26420b1cb4108da00c428c83ff10ca058c419885c80c323cc0038b3d0a9e298c4da8061007a091c0bd4061967a26d4003854f027a2d0440e87c71302195401880610c6205d42a9417b930219520bac17b02ea1fd2042c9a1103a2b245768b2f0afa0212030c54f136a0b5c030860b0e260812198c7c30cda20744798ac914c60cc42738259098116de3e1866d103a298c09e82390662139c260c53b12c21b0a042c851010a0b621c8cb410f8609640b0c39500f60582025c04b0bd60e4426044ad8bce12b22d8c14b0837046c30642918522106a1c3cb430c1902ce1f580b286770cec40783868b57)) (q (ReplayFast.packedGroup 6 0x163c40e834505b21534342804b0a3d026e5a08f0b048e0ee442980270ef62c8c6638547136e26944b78317110e0c3c2788767196a20242e78b7d0762175c06d8eab16aa167c0678415032e36540ea84b311ae2dd40db4017802e007c3fe803f0de62d14574809b07660c645a1800d0d1a0e5409e825f089a091c4298519004e1dec59182f90aa2151c2a689b71406085448782ff000a08a408380bb168a1f1c20b820513ce166c296857f030102ee0858371060e0f94068823d1429005e5a182f7003e0e5438b801f04be2d0c09e82f905ee214c5a0803f0de62d14574809b076600343468017138a2b1402f80bb0196243c17f88e3082e03fc3d68211000a0854551860b0b3615f429640cb968604f45e2868881772d143798bb5049a2d0204dcb43003e00fc006868d04be046c1e5860c810f2b544278907119e145203fc031169901ce40e8a610d560c54025c53b061e1b0a015c7b9005500fe5a1801f027a0bdc17c8892805713fc20a86bd0e4a0e4a00fc007003e29d4328802b15e220d401f86f30fb219b409283c5065a1b1c3a084570a9a1b4c464804b061e205c2b88a3f141a183c18183850dde26cc243404b872a0ccc42988e7118900fe0158979003e25a45a1803f005605340a58311013500fe5a18007003e00ac37c803f12f22ac44798af114ea1944338814d02961f44188804b0956035c2a681768097221c5e6891a807f007c41a8af1000e0b9459e8a7500562d0c1ca833311ce214c17b82f9118a0cec15181eb118e052200fc02b0352001c00f866d005600fc039808701760a6403f84ff1c92142474c8eab1d9604943ec86f31e36351c69a829f06c61b2c27887811cba14340708341196a133421a85cf0bae10540658215137626d402540e180e6001c00f81250cda00fc04380bb053201fc27f8e490a123a647558ecb0de63c6c6a38d35053e0d8c36584f10f023974286899909d2260c1d985cf042a175c41384150a3632d402540cb8ebe24a4531404b85b6032c5ba87b90246282c46b8eaf09860f4402540bb80fe00ac5a1801f007e01cc0438e490a123a647558ecb000e04943e1866d0de63c6c6a38d35053e0d8c36584f10f0214340a6814b0482104418889990a6236544c183b308e2173c18c80bb0c6620740c285b709ce0d4465a88f511e22fac41387f3099a0bd42b8851b0966278c2818b751e12178a05dcba1168102de35686b880ff00ac5a1801f00e6001c092866d0de62ba41988ac911e62ac40aa8b41007a02dc0158b43003e01cc0438007024a2ac418c8331168219b4479815515d21f640a6814b04820c4442984310866183403f80bb179a221c0a98003103e11641ec40bb93761c0c1da87d7000620dc15a8459179102de14c80bb0e060c3c443821505ee0be44db8be3101225541cd8bcd000a0a8c03e859f0622040c18380ab0466034a043cb4305cd01ce003801f024a1f0c33686f300562d0c1ca833311ce214c17b82f905460ab40438b4300560ccc01f82f705f20a8c15682e710a60e544738689000e007c09287c30cda1bcc1c888a7094e00f41d9831916460ed45dd882706aa139c49d829906a2207c11c880f0c4e054c112807304d6027c05b88ae810f0f3c5b983b316820c642e484e6807f001c00f866d00562d0c070803f02ea00fc0708007003e04943368105010d05d60ba899511de226c42781250f8619b40a6814b04820c4429881b508e2151c29c8351077a189c408816082eb0a640d481b482c3219c334403f80560d94070884f1352001c00f81250fb21bcc0158b43161a04644828ae90722198c0df88a712fe101c01f81c281c32d0c173401f803e001c6a38b431a6a0d8c070829f0d9613c46e08a9905c20a5c015850d1d56058474c8509082a06f401581750ce225e20dececb05ce370478d829f0d9639745a18e490d7a13fc39288d70986012c1e88eaf099a282c3dc81a90ed212cc4bc8d95029a052c208404b955a012a0bac161000e00ac0de8eab02c214240038d47168634d41b180e11b822a6474c81750d7a1c9427f8e4911de0a7c36584f105c20a5c20a801f00563c6c72e850d029a052c18882f7125e190406b8d95050e17645a08f0b0f720ee416e8a0b095906f614c81a9036b035c2ef841f0a2905d65a182e682c3007c1b2802a81af1f8c2ed814e81472cf42a7858b12fe0e8a00fc02b003e25e2043cae9135223cc14c8702803f1be40158b43000e19c40a6814b062223cc051801f198e0a0457487e7136a1f4c52a81610091007e0038671010e00ac4798b4301460b9c0aa8d471a6a0d8c070829f0d9613c46e08a9905c20a5c74c8eab0a12105435e87251d96235c26184ff1c923c6c72e850d02ea1ee45058eaf07a2035c17685a913361a946e0800706c6096440d801e82c32274400415595622ba459e813b01661f9c2a7859d136a0a041848a550bfe096c32c82668147001c043802b15d21be408c80a3020a06d40d485b2820b265442785b9000e04644d48ab1005623cc5648b4302960534188867115d2177c18c828708960ef417b84330c1a000c1da881f125e01fc22c883708020d4a051cb4305cd021e043802b1686052c0a68311072a239c003867115d21be44828119109e06fc23d83b305ce00fc0a787e3051609bc0de860c810f23cc0158b43029618340de814d0862) (q (ReplayFast.packedGroup 6 0x2d543fc8a7d13ba015c1f84127800e096425489e913c203ea073c205112e166c3cb80e6824706a42a68723148615ac08886430f1e1ffa073c30f0b362d541ce8471128215ec02b4081821608a4003864d03522d04254810914b2078c32980811682214c47c828b12f21c2c5588877100a1db45a182e7007a081418c854d01cd020658f819d07d205cc1eb83db103e2d0c21b81a9168212a41ce836f10a623e4142828904ee0a2c4bc834104b21f84336814f01021474381853b17c621fc3fc83188237214c114834115b21c744178b41095229641fb819f0af1042e19f860d1685041e5a28ae9138103a654b80e9082504160a581a5122e19b40888b3d0a9e096442982e70f7a16342228a71024e1a72081cb451586201c46c40ff800e2cea07dc77d1092080a079c2791a8e0d8c1f940ed8abe0bba075c46b109503860c680ea81b7069450340d994c2233c22940d79b020d8c1a340d1946e054a067c55d0cda0c02065cd81134e0a744b78ba51a8e34d41b18b1502b500ae72e802a819305fc2b340ab844607d42868d81053900ae72485d7005501de03b80db0155011614587d90491010e0218044818f01ec13684bb03c902f641080ac80ff2804212807e81772cf42a782710b7626d43ef809b03fe1b12056cf09168239742f7872511ae1ee45058eaf07a2031c17481d108760a92054c9a3077625cc132409b8f8e00f45a0408782ce16b458840859a8e17a203fc7210f721c9450588d71d5e0f442618aad051a074424e81c10549015e18782151012001418383b08097265401fc90510ce1fb2013c30f0bfe13ba011c2551489005e53e821500da267c210400d96b22d12003cb43000e0bc2005c407073d001e5a1801f027a15640038b3d001a1d74005865104be2bc45b386f309920be40764007801a1d740058b43003e04f400385f7002e25c2006c00b1686007c09e825f00be00340118027168a06ec5a4862110a627f43798a750ca22bc441a8abd100a05241d986250eb61d841da845714fa26944d9894f14761404243867e804f002c57386f900462d0c00f813d0ab229d4328825f00be20d442982f90c4a03b422b87f7075204a443b814910521d6c38682df063626944d9894f147613cc210889f0ab62c0c5a44023800e002c1728b3c802f06ac3d083c8801b2d040058b43003e04f412f805f01f600345a286a7167a18845a08a750ca22bc441a84630e7628d42ca82150c4a214a006c00b15ce1be400f8b4101f629d43288b43027a097c02f8463146a115c165400b800e00fc0928b43003e04f400b800b089a146417c82f710a6091c0dd84a1001a00fc37987fd04be017c011862100962d0c00f801700160be44298247001a00f4013404b80961bcc56a808506322c8c3bd89b30a8e153410a8a7d02be278c4f88a470be6124c14d404b80ae0d0419f831107aa041c1f283ef07b6126c5d683050095015e5a1813d0c42113428c8461037612844cc805707660fec5ae4057827a094c27d848e8097298c18c877b0a8e0c3c33f83b11011009e4798ac914c60c64591877b0a8e1534443815f040a28645e64023803e001c0058247007e2cf42a7805708ed002e5a18017007e007c00580230c422d4a011cb3d0046001c2a7803f1682002c049801f103a2b545a180170de604f412f805f03521b64346824f09960c4c3d582f705f2082419f836f08f2058c5594023800e2d0c00f813d04be017c00b8b4115aa207400586450c62153c011803f0de62a6c2ce85ae80471a1c2b980310d81002e429800d16822b543fe881d00160e6c054831902a5002e03f801f0ffa13fc72e8e49000e351c5a0800d196a002c5a1813d015a0aec56a80230ece173c2eb80170c4236542848f091d3200fc78d850d004e2d0c00f8017001a2b5401186210ffa00fc379813d00620bdc17c80870546021418c80610682026a013c02716822b54025402786321bf4013877b1d9616d42a38eab16ea1fcc26c40a98b02259449b408587662ce41a0899880ff2d0c00f8017001a2d0456a80230c4200fc3798ae911e6163c1d98319015200344798b41003e1ff440e8b43027a0e6c042888710a601fa054c0a910a6026c3bd40a995aa151c2a6815f0c1626aa04dc00d15aa008c00f87fd103a2d0c01f813d04be017c53c8a6f00621aac064853b133e267405486c309de1c9c07184390aed018618c813d04be0e0c473885305ee0be45918b19006202f43a286aa804700345a18017007e007c3fe813d04be017c59e868d0276153c4da859d10a60bdc17c80610546008c1a08a6316460d5401880d880471bcc320899910be008c3258942801b2d0c00b803f0de6007c09e825f00be0e54199800d0376091c453885313fa2ba436c88e707662c8a006c09b1686007c01f800d002e1a343108b5281372d0400b83330cfa0e5400b83331686239c00f813d04be00fc006868d10a6188432d86f30b1e2ba43e383b3164611b45dd851905ee0be42238b1905460a2413b83a104c220941c5851d099e14ec03e88750cd1005e00b803f003e097c04d8b43027a14945a9409b841e00fa025c6330f86051a00bcb45002e2b2474c803f0de6007c3fe84ff1c923c6c5a1813d000e097c02f8e5d0a1a351c57480f3041e0a4c47985091d962c245818a630632026c14987af0d521eb45a288f31592) (ReplayFast.packedGroup 6 0x10fa037cb3d136a167438a839d08e2266419f89bb051e256410a806f045210fa037c17d00f220540374079967a1674016894304e2152c102852d124a01be5b0843f086e219431c4061967604540078b3d136a1674016800d006606a4254834d073a1c5428d87a50e121c1c4a48270807b2cec08a800f167a26d42ce802d001a00cc0d48b4109520d341ce87151712146a006cb3b000e00340168003006606a412c800f167a167401e800f167600340168b3d02b226d40a1403d8a8a26d413885870e321eac3c780610d421a6c5a08111086e12a444783da801b2cec01e8033001e2cf40d885430da21b2432985dd08da01bc046808f1676001c0d4825910a60be417882f705ce196453c83190a720ed41918567106e17fc1fc8af500f21aac0a5880f14c2299c188807116820aac2778513001a103455d877280f3037c32a406f801e26d459e40618a5e1c643c7880280672cec00780331679012e08e831080670a2c3ef8328801f2cec5a1800f00962ba4072803d12ea053c42982e700662d0453081a9103a0b4447986eb0bc2280c381404d95621eea025c0071b0203940258d35053e1e5400782f7009a365435682f1007a25d40a782e709fe39747248d4709fa0b045d285cf0bae214c0198b4114c23c240d482591d5601841b2899900e23a6440e8509082a02bc37584cd068603742ef80d704563b2c56580bc80c3039401e800f05ee25d40a782f910a60b9c0198b4114c206a43068531045218fc238881d00c2001c0d4800f05f214c425282f7101e23e4144825101ca00f40268975029e123c57a863f00662d0442982e7103a1bac2ef8b5d08263b2c6c0804b1a6a0a7c3ca8d950d5a351c1608ba5196a133406b81cd1d3225e430682291d56392427e85cf06c63c2435289a1179a0e0c38180cd11e223d4663871d04fa3c6c15c4061965e075c181404d825e2e4a025c1a90dc20a2409e8253001e012c24f8b5d05de1154252839900f1012e0d486e1051204f412982e700662d04007825910a60dcc1bc88ef009a0bc41b98b2103521b840198b41001e2c3432b809b101a02d40d7860d0452012a026c53114a20d9423884a50c3e279440e89950afe259c44088d101d900f6338866d12f100ce00780070352096401e803300de2d0c306403d96860bc45a18007009a2c844bc86710296003c0d4815701ca25d42548259007a053c03087110e1e0e34554854d0cb20b9c16c853715d22ac418c877b0d5629e4533860d035e2b5c2cf811116aa257c187843909de032405440619686039402689790ce225d40a7800f0352055c03e846d14ea2eec4798ab100c20c6400186d108b20ad4329864b07fa20dc07482d91146061a074c04913520c8a03ec0e512f219c44ba814f001e2004030cae911e6177c4298048809b2d0c1788b43001e06a40ab806101d22ba4072870b00fa1dc4549810b000e2d0c0728547000603a400781a902ae2ba4385807d0ee201844ba84a904b219b43688801065a0ad423682470ca608b422c83fd009a078402081110b1a048c08d410b85ce0494336805310a62f34036404d80f6073c561804d07ad01f600381a916860964289873f00e204243064061800e06a45a18259028e003c00381a91686055c074870b00c22ba407284a904b21dc403e8927072a0bc45d58111024a0c64501885316460ed45dd882706aa0ac4001812280fb03a4007800703522d0c0ab80e50e16018412c82f102ae23cc574870b0ee219b44ba84a9024a01f4093855d15d21c2c3b8866d12c6257c4b0810b04ca033c4ae80030a8e14e432984590cb218f41fe87c1045a01341ac407d901201f40f080410222046c02b83e0828f144c39f807102121832091c43714c2276208dc0910006151c40086d10b1a257410886c908da10dc53084090ca608b41a9804d07f90186074800f000e06a45a1815715d225d412c844d03ce1e4c567877111e617c44f087c905ce0bc408589a1011e0182085c96106fa2c6c18740e98342003e19e833f001e203c5a140e7817e035a00bc87d061e20d43288b79070a0b3c11f89a51366005a040c7af083101fe2cf8595085a034a029c7d9029e2ba4381400f896206a44bc864d11f20a14085811b06de214c3b5828b06660d040408b4305ce207400787c715862ba4244870b156219b4073803100fe11b412c88910d56220c5bf853b13c220e44a3830700a60d5a03fc6eb029e1c0a007c9790cda02044298b4305ce2074375833f0216001c0d4833301020d044bc885306de2d0c173881d09fe392472e864d11f20a1408d8f1b06f63b2c3b58d811a8e13f41608d95051614247558e99067a0964352800f14de00c453c80e9029e32d415d8ba50b9e175c20a812305761ab46a382c1174a3aac2388acd15a20e743818a5516aa26946638b7d0b2a141c29084e5068e1fcc565807e824720244a0857f00ae1aac2ca889111162562073c81d03521dac11488f9050a0a2c3268259024626f459180e717c61892093cb0914f22bbc2ab40e9829e0c3a007c81d09fe39240078e5d000e06a43b582291b0223e41428d4709fa0b043268d95051209dc14585091d563a6412c86a50246039c41685f3029e0c3c1c289b5198e25bc5d286ad0b9e175c20a81271e12051c1ce8471094a20244f08941076232d401280e909ca0b540e44147861e)))) (q (q (ReplayFast.packedGroup 6 0x6ac4c4898d131e25fc4c280331a6a0a7c3858ae90df237046c0836304b2003448b8583053a023412486711a8e1e5414583ed0efe053c54c85d1005e3aac08c80ef1e3601dc01c82e704b2081c5c740399d3220ec49f8ac30b961c0c01e8509082a00e42de87390806254400788b10365003e72e8b29010e003a017c397072a10a2004c009003e06ac01d85bf122e052c038860c8013007c0d5803b0b7e09641248009000e07cc289400f866a01fa004c01f035600ec2df871b04b200cc02582490516153c32c800d168a002448b814b029a11ec2de81171312263c4bf89851682182c224802f0c1a01c45a0828b04b2001c1ca82ff063a12d45bf856f03d2167c08884f50c0e18145a88a5f14e2003a017cac3081e00bc05182050fae05a415a403b803e2cf423d87a4805f2584257401f803e00345748b44803f0b9c0068989131e0f045a0801f028a00ec0d38140803f263c4c4800d07823c2c5a0855500660bc400f8093131e262400683c10a7a09645a0807b01b604841ca8471131a25fc4388025005e24cc43d40939d32397427f8e491a6a0a7c3ca8d4709e21e046c08ba50b9e175c04687b9168a13341b180bf01ae1af44f9822f14161504047cf1b077201fa046c3631a8e34d40468dc10b7e2cf46638cb50d4a0b4a017c437070e12340d3802e811b0d8c69a829f0f2a351c266821e80ff3aac284856080eb1b44366832680b30dd44ad403380662cec09e8917034a069c306403f8e162ba44eb4033807e2d1459d866100660bf41bd805904521c1c325860d025e26644eb405980fe1f6401f8b4516761984134803305fa0dcc1bd8853011a2e844cc8b4111de01d43a685d50afe016444b88670cbe292a03fc03f168a2cec330826900660b9c1b9837b10a6194c32281390c1a2e8411289991682265440e88ef00ea177c2ea857f0182058201fc03316760dec17e808d0e162ba42ea87d9161a0d243258995007d00ce2cf80930fb219b459d82690b3e023c2ce8b3d06e62f0403f8bc10b3e0dec0198b3b035e19843068b1d0ca600f203fcbb5168201dc271807f0f0e03743d1409383560b9c1b982f706f60be44298b3b04d2114409f860d163a1c2c14a8b7107de2d0447780750dca15fc5cb408f85ce0bdc1bd82f910a62cec586897d160a2c2c5a283dd052a2dc432081af0cc22bd45a0860d163a2e0c40e86530846054a046c12f173901fe5a084e314c900ce59d80ff04d204d403f8b4500662d04087844d095205ac02a82f9011a0c4408082f2811b01fc0198b4105f22e8c5b84075825a0b4430f403380fe2d14046866106f6262c4c38b3b04d204d440e837300ea029c05c803280eb01d42f8408d91de02344ca87ec811b2cec4c6807f168a04d431d8b95006610fc1b9861080ff01fc2e085c3011a04d422685a4811b21845a0407f961a2b7a02acb41089a043c02a878680fb351c14f86cb099a087a03ccf0b046e2d02037c30f167a1c0c5aa89b700fd0186574838d0a7900ee12c824f00760972028c555020e1212025c6710cda091201ec14f132e177a005c9050b3a002a01dc5bf0b0500ce29d803b172d00c63558852805b20b428d400f838a180a006cb43167600b419e833f101e25e40078b3d136a0d04018800d035200cc016803116760cf419f880f12f2003c23f860d023e02ea019c361033a2bd4381868d0f4a10ba016c0310952003c59e802d0a9e003401981a902ae1e444798af50fd629542ce868d0e8619140b2820b01620182018c00d006606a4007803d0062012c2758b41167606a4018802d001e00cc006803d009601bc1688b3d00a220744ca831300f20fd44bc4051968200c401e8b3b001e06a4019800d009601bc59e89b50a9e214c1898049146601444a1852b0b32110203cc09701262d04338862f09460cda037c00f167a16740d4806f11e60c4a037c00f167a153c4da803309ea003418784cb08de0f1c10a8603026621c4404404b967a26d42a7859d13321e14241806b042900c601e800f167a26d4016854f001a00cc59d81a906660cf41a0833f101e25e403784cb1682003c59d81a9001a00b419f833d101e25e41a0803306de012c4078b3d136a2d042a7830f12be258c018880f167a26d45a082f90c1a2acc09b81d914c20412018c57910a60bc45198981084e26e40188a790f8101be2ce868d13761c543d5839d08e201bc598821480df19143ab806182f21b22025c80f167a26d417c860d103a1254559813713c229840824031937200c43068137177900f60078b3d1676001c6c08cc5134e0a74016896f174a153c6a3800d006632d40d4868d0f4a37044bc8b211532052c0a686711a6a0c440e580f313320c3c5a082d1167a167428489b51e12331475585df00d622fc76582e7042a1b5c0968e4902663a6427f881d01fa24dc41086b5015900b60068033167606a412c800f167a00b408a89350b3a26d401e806100960d043f888f511e226640358853103a01bc3d08707013d01be59e859d04fe1d3421782150c46250c314816d0589012e030803d167604540078b3d13fe26d42ce81a9028a0034019806f001e2cf44da8b3b1376018401e859d028a00b400681a90f421e9438487070f1609c42a58949112e0a3c49e8815042a26641ce8b6108e20be421b804b112901be38a8af513320cfc037883701d6) (q (ReplayFast.packedGroup 6 0x33c0978471000e36046a384fd1c920b0469a829f0f2a0fb42e78d950d5a0bc42e9814f10a6010c5a08109108e10f2021c0c51d323aac0538509082a0c6448e8b550b3a331c06586bd023a036a01bcb3b16820be4067800704b2032409e80ad021e04bc23880550f0e0c1c2ac877d04a2062c0218289006e18643db4157800e36046a382c106c60a7c36583ed1b2a1ab4266834682533aac74c8129082a036a083c5470a69022609c80cf02ae02240304103819e032409c810300b204d207cc0071b02351c27e82c112de0fb42e785d706c634d40658b1513e6046c08340df85ee031659d807b05fe080c34480c501f1005659d8011002a069406f4169824a254a093ce5d16523b2c72484ff0f7222b4117812701b5028e0a181748063298405780c9014e028c187831916aa166c3498030820f041c06d404796760e545018046811f20d40478205028605a445286e682d3068c1b485751152118a034c069167a15240b441778efa0922099c17702662b7a0bbcb3b00122d0a0b9c8ad02e505d60b080da82e7049c06d41179a6a045a066cb3b026611ea006c00d019904460068110814700340514087801a021a019c00d0065027e006809e81af003406b404d801a0132067c00d019d014e006805280f3003403c403f801a00fa081c00d020501860068060801700340054051801a0142064c00d0191030600680c0805700340154171801a117a01ac00d006905ae006856c82d300340fe8b44817f003405f40bd801a02f208cc00d02322d120b2c00d046d058e00683de82c300341e040bb801a02ea0afc00d0799056e006834f16890276006809c8173003405c4095801a025205ac00d016902c600680b0815f00340574159801a1ada054c00d0151029e00680a6814300340504157801a24fa0aac00d11c5026e006809a812f003404b4093801a024a0a4c00d1765051e006844f168905160068474811f0034047408d801a02320a1c00d106101fe006807e80ef003403b4075801a01d2033c00d00cd0506006835a80cb0034032413f801a22d202cc00d00b104e600688da826b00342ad403d801a00f201dc00d007504ce00681ac825f003429e412d8356066c3a6410793e63aac08341299d321c8408e41279d560baa091c67b167504863ca829f04ae34d2083cd81043e1ee427f810681c3269c14e8ba50ad2038403140e5967a250c346406b8b3a26d44dd806b01ca266208fc19b04962d0a08ec50908b5046e7558104819b22d40d884d50199010e0218b6e8053142401440399d3200e208bc36304f9044648c89330a79042e187816f0a8e233c29940db91ae168406d4107915a0baa082c50908e5036e7858b411e360ee406d410195960d8c28b408780fe021c29e40fd904203f206dc5e701b503f62f380fc81b7143c06d40fd8a22036a05fc8b5136a02fa02dc2590b62016a009c0130f3d036e06d800d03b5005e3a0801680a3032402840d78fba035a011c19b004500fe01f8b44815b003405640fb800e228207cc1a70ac903ce003821881e3001c10e40ef800e360426b829c81cf3604073406f94aa01ba076c00915bd03ae69a80f281d3351c26982be81b7036c15240e58682138206fc80f122d037609e83c8800f001c59d40db83a60032019c0331689035e0938b44809b01345a240cf91e62d12029c053168903360788b4480c301845a2400b80162d12064cae9168903060678b44817f12645a240bd84862d1205dc3bf1689027604e8b44817305945a24095812a2d1205ac1ff168902c64b68b44815f1f1c5a240ad8c9e2d12054c3a51689029e5588b44814723cc5a240a18aba2d1204fc19f1689026e2e68b44812f24245a2409390ee2d12047c381168902361c68b44810f2b6c5a2407f95762d1203bca8b168901d654f8b4480cf1c3c5a240658e222d1202cc9cf168900f65818b4480772c245a240399416007a019cb43001a00cc1e18b40806700e459e88530066003459d825905ee0b9c17c877d0f32067c336803b007a067c03380650e3900f601e835d15d219440c480f9008a049430482b506be04a434587ba807b2e4c1128a6c80771e944fd4039833e0adc1d58033001a0d9c4e989d112862cec003825905ee0be415b8189100e10141128597037203ea019c0330f5a1e740068a7500762cec47983c300722d043538b3d007a214c00b403d84b22d0c0a28285049e069c0a0403b94ea151c276403996860b9a019cb4305e100be59d80071682069c422401f9d56142453f401b90f22cf2007ca1d0c8a2cb2005cb3d135a07f4574838d0fce150c0054009803e06ac01780090e16055c1bd4009800e0964004807b003e06ac01784bd0082003448b8039168a160c08c843100360c1c4384009801a2d14574801f000e045c4c4898d131e25fc4c2803b001a2d14574801f03560964124828b0b06245c3388989130a02840048075061900260178dc1001200cc69a829f000e360414e801f0356160c3ca83ed1532023474c83631a8e16f42018497010e00e4785877f0ba2003401e83b91e363a6424b8087001a05c475583d3001d00f6724820109b608bc047403b871a00ec5748a8f105a016201dc5e50332064c0ca89390fa60af417d85c68073003400f8117131226344c7897f127e075c173402f805e2d14006402f9e122d04004801f022e) (ReplayFast.packedGroup 6 0x2d540588e5d001e370478d8ecb0fce001c6c08cc5134e0a741b18d9502da00640d580650e5e160c06e8917129236ac6a3896f0196021469a80eb0ce2072c27a847d08ca168c5948cb50dae180c50084d1150204141618871098e00d200ccb3b019e001459e859d019226d41a58e5d1b823b2c3f38cc50f0a101c09781611402085423885870e321b8c2a285670c0600642c4802f067219dc18580f88033001459e87e7002a080c0168852802f005478d8ecb019e032443880111d321af42848415023a00ac06d80e9043604e4028853f0269004659d82e3072e0042009cb3b000a2cf43f380c9025a04ac2c189170ce21f2a007c005167a1f9c06780c9028202a44da80b900361ebc2dd894302da0562002cb3b1686006400282f70f31001659d8b4304b200143ec8045002a069c3064005803a003c328883514ea001411a80cf0192056c049832d0026151c2a68463042a0da404788a50cd6005a00ecb4305cd003e5a182e7001e2d0404d8a6100322d0c0028235014e007401f82f6803b2cec12c822500e20b6401b400f9676001c00289131b2a36046a382c10ad200640078ecb1686088412c810d007204f469a829f0f2a1ab45ba82e10082007459d8d95000e360400289130442351c1608569168600e409e8d35053e1e543568b7505c2043400c800f1d9608d406782590efa00fc20e801f08e20b9c05385091c920c64428882b00e604a42668100808301045a182f680831df401f841d044a0b9c2848e491056010404d8149135501060948769020237040218b1480732cec5a180050032032401c801d007e077c00f81410102138a01ccb4305ee2cec5a1800f02f613fc26e8e5d1b2a001c6c08005122608846a382c10ad239242e785d7021a00647558ecb04b21df401f81df083a08940a08e990a12040c20a80bd01b6331c08e896f016d00765a182f680332d0c17c400f96762d0c002801d003208d40678133008211c40238049122e00e44ca800f0096034440f87750861012e067885710aa012a007c995019e051c05d8a61103a054426f800e80732cec5a181330092002412c82490516011c0208005046a01ec1ca84bd1682026c20c884f015e023404a80388097262c0304049968606940d3860c807f00fc101404796860b9a020c0c9000a08d42ef8995109e0364467840b0eee26fa01fc1a502961daa00fcb3b000e09640d3801e80732cec18c87bd0d3a02442a38afb0a6900b659d80cf009e012200fc071008100160028b4280270cb42a68142800b001417340118672080a007c98b0111001659d82f9000a0bdc3cc40059676096400287d9008a00540d3860c800b003c009801f1682001411280930ca600e2002c0a7019e001442682d90d5e192c3e589bb114a228c1bf400596760bc417c8013001e007c00880a7168213fc72e80071b02351c16084fd1c921a94067825906c603246ca8005014e033c325866b100a0ad43e5814f0da21b4c36788171376209c46489610ae201b40fc81dd090d001610280011022027c016882d01161df46638077009625bc0a786ad07da0c642e78153076a175c4ca8cb502460d1c00281270296042408b841d0a16200402b400596760c6417c80cf04b2080c03888af008e0c1c0718057000a041a01cc2f70c1a203c1b6403786321aac27b89a10f79007e06780c90206166c3c28b55103a0c3c3758852801f004c0078b3b083221443378537019e032453081610f5e0134538836b029d003e59d82f105f210640098e4900221ebc007828b10160bda007cb3b014e397427f80071b02351c27e8dc1075a175c00a8b410a1210640048ecb0a9a2144067836301920cb400782471a6a01240ab807d05fe04a2009cb3b05e213fc72e80071b02351c1608e4904b20d8c0d5814100ce019405680450096370409082d91a6a053c23283ed153227cc08d8013015e022c03a80108027023429b84190a9a01f40268009065a1ee45308ecb02e5004659d8011035609640a0824909fe00546e082f9006e34d40768ecb05e2037c78580071b02351c27e8e4905820a7c3ca83ed0b9e2a644158e5d13e6046c4108e990d7a047446b8f0b168239240038d8106c601f43dc803902c9004617c80370022052c01f80131d9634d4428801f1676029c06480cf025e096474c86f502220bdc062816902ed007e1788f0b09fe001c6c08d4709fa3924160829f0f2a0fb42e78157105639744f9811b10420d8c35e811d11ae01e400f815d00fa370401980da8027052c2848eab1d960324067812f028a001c6c08d4709fa39241608d35053e1e541f685cf1b2a1ab4009804f05fe203c74c822505e2174c02a84150d7a04740514013829619c459d80a7019e0964064885305ee18343be8013008a167c0a78b550632247202ac0071b02351c1608d35053e1e541f68a9901963704021c0bd198d00fe0768b3a802300440768b3a80230bdc59d825900be0324067812f00fe11c401b8007168212e417c877d04a2077c12782890086110c01f8b3b051200cc3be8ecb000e36046a384fd1c920b0469a829f0f2a0fb42e78d950d5a2d0412c8363002201c406285130a12089c26683431b560d1c565882b025100fe101836d0212194c0f1803f0eaa167c11887e104760e9c06a80c114f20dfa021cb3b03be00cc12c877d0096093c765805f0192))) (q (ReplayFast.packedGroup 5 0x1f043e5830f0e6a07ec07180c30d46200c4f58b5710a61baa004ce9916220022009c00316820034173800702be1f6409f80590002053c053805d006202443e54003800e000459d8013001611b453a800d027e1f6401d803d014e005c4b38961002a02640a7810b0f960c3c07186530e92000c22c813107fe26dc106821301a5005e53a846d000e2cec00087d9027e017415a80a70192053c3e586d100420c64413881700de15c41068209081a0ffa00ac00700022cec3ec803b007a25944b1895f12ce026400a80010b3a26d453a846d027e194c3228131123e02fa00ac2b504f605ba009c007001a002c53787d9007600f459e813b0026258c0c180a5004d004e59e859d027e03245aa400d9676000408a400b8016001c000813f0fb20324400814f00a60c3c4db8b5500ba167c190400b80022cec08a4007967600040088dc1000e2d0c08a892b0015001e5a1801109ba00040078b3b01fe001c006807b072a066c07782591b820454495801508f6245c124814d05fe0b9c59e8cc5097e0a2c14184ff0242183413985651c92153c06584650b3e07bc3dc8b29002613d406385131e3603d4784841302d50036000819b001a1c6c5a1400d967603fc007800709ba0044000800d0a1204fc7558e99033603bc12c8dc1168624ac23d8917049219c40908b3d198a0a2c23280cb082a059c08e88d702e20324053806b01661f2c39e8160801b000459d819b04b2160c23d824504922cf4338828b14ea26d4006401380022cec26e847b076d00466c080fe801f397426e400b88f633140754009800e00a408e80fc800f3b2c0008b3b02660964003811f019a0462003cb431676213c004809700022cec099847b135a2cf2002c071004a2cec000819b04b2001c079851308b207b40f8808307fd00065a18eab05f22cec0028b3d0b3a09643f380cf000e0324007813311ba124400489ad002a044c1bb801b16ee19140d5874f06fa01a40058001032a064410180710a2610ac07d400f819e001459e818f05e2003c0028b3d0b3a033c0648b55136a0d2c00986450fce02d410b8a01000a2cf406489b50b3a033c0078b550696004c32280cf000a2cf42ce80c9136a0d2c05c87e70dae004430184f50a8a152c046809c80232cec6ca8005198a269c05580071b022cf465a80e1001e370454c82e1052e005c59d8005167a167400780cf01922d544da834b002600546e08ecb04b21f9c0038d81198a269c14e8d95003201dc03a8785080e1b5c10a85870e321b8c2a28cb50ace018c070860308ca2a644388e990a12105400886bd023a036c429807280332cec0678005167a167406489b50696) (q (ReplayFast.packedGroup 3 0x2d0400484dd00022cec5a1894d167a153c4da819b0dc20a0c09e8023097203c412c86a7026e214c17780f7071e0012004c0131e162d041dc8b3b0002002408a8b428013001c00884dd001e050405084ff1c9234d414f829d03ea00cc78d8363027e1e54092866d1686035c3ec8003174a0034043846713e6002459e813b0a9e196400582ab017d002659d800100b60022009cb4305cd003607f80111a6a0a7c14e8795174a351c0738d350999002e4da859307d613d2001c0070cda2cec12c8001000e2cec0058a6f007a00ec00984ef12c2257c4b1896500062d0409c80c902c6057c02c80e5001a1f640a7832b14c2) (ReplayFast.packedGroup 0 0x2d0c0038001027e000c0aa40018272))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40000a0a0000080a0001000000004000084084008000820000004000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40000a0a0000080a0001000000004000084084008000820000004000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40000a0a0000080a0001000000004000084084008000820000004000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 53, 59, 75, 86, 91, 98, 103, 122, 156, 173, 175, 183, 205, 207, 213, 215, 234] 0x40000a0a0000080a0001000000004000084084008000820000004000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 37 ≠ false
    have hv : Q7.OrbitH7.ext p d 37 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j17.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 49 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 = (z 0).1) :=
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
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 106 ≠ false
    have hv : Q7.OrbitH7.ext p d 106 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mpr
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
