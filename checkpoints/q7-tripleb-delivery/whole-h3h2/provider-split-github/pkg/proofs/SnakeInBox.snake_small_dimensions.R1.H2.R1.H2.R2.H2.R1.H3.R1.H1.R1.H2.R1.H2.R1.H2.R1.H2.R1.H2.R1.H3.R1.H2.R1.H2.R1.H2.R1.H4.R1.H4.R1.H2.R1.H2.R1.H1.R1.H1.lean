import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xf21dc39837) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1da2c4568ab) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x2023846e8d9)) (.fork (leaf 0x1b22e44c889) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x1de33c5788f)) (.fork (leaf 0x1f62fc5e8bb) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x19a2b44680d) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x2102202402803004)) (.fork (leaf 0x3603c0600b115c2b054030) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1822844f891) (leaf 0x126645274))) (.fork (.fork (leaf 0xe21a433865) (leaf 0xbfd782ee)) (leaf 0x1a631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1c234467891)) (.fork (leaf 0x12622c41803) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x3f43f87e0fb1e43a86d07a)) (.fork (leaf 0x15e2ac4782f) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1de3a4738a7)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x11762726c))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x1ee3cc6b8d3)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1f23646b8d5)) (.fork (leaf 0x13a2644a893) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x7e0dc17827)) (.fork (leaf 0x17e2e45b837) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x2023c4748b1)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0xced96242)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 93 [94, 95, 125] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 88 [87, 86, 84, 96, 120, 24] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(prev h 4 4 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(low h 125 [126, 127, 121, 117, 109, 61] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 8 6 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1be33c4784f)) (.fork (leaf 0x106a0b) (leaf 0x12781e))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1da3a4728a5)) (.fork (leaf 0x17a2744d88d) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1021842e859) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1762ac4d83b) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ee3646b897)) (.fork (leaf 0x14224446889) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1e62dc59893) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1da3945686d)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x13d84a))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0xc758723e)) (leaf 0x1ca334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3a43c86d0d61a834c61052)) (.fork (leaf 0x19623c45883) (leaf 0xeddd43a6))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x2023f460881)) (.fork (leaf 0x1622bc56831) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1de39c53867)) (.fork (leaf 0x1be27c4b81f) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xea19422825) (leaf 0xb6d66234)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1c23746689d)) (.fork (leaf 0x1ae27c4c897) (leaf 0x107607262))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x1a233c2884f)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1f63cc59873)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0xd55a3344)) (leaf 0x1da374668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 78 [77, 70, 94] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 93 [85, 77, 29] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 6 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 105 [106, 107, 109, 97, 121, 41] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 17 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(inc h 1 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 10 5 (by decide))⟩,(up h 102 [101, 110, 118] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1de37c688cf)) (.fork (leaf 0x1ee1dc39867) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x15a2944682d) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1e6394718a3)) (.fork (leaf 0x1762744d81b) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x17e2ec5583b) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x19e27c4788b) (leaf 0x12e82c))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x14620c11803)) (.fork (leaf 0x1762d459893) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1f23a4728a9)) (.fork (leaf 0x14e29451883) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0xc357f2fc)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1a233448851)) (.fork (leaf 0x19224444809) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x2023fc7d8df)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1de39c718a7)) (.fork (leaf 0x14227c4781f) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xca18c22825) (leaf 0xb2d5e2ba)) (leaf 0x17a2d45683d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1aa2d44c895) (leaf 0x131832))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0xba15426845)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1722a453889) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xee1d439863) (leaf 0xd259d338)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 93 [95, 85, 29] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(prev h 5 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(prev h 0 6 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 49] (by decide)),(prev h 9 6 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1a233c668c9)) (.fork (leaf 0x1021f43685d) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x109147) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1622bc5388f) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x13a2544681d) (leaf 0x114621440))) (.fork (.fork (leaf 0xd619431823) (leaf 0x1da394668c5)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1be35c63857)) (.fork (leaf 0x13625449883) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1de39c5786f)) (.fork (leaf 0x1ca2d452825) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0xcad8e240)) (leaf 0x1ce33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1ba35469855)) (.fork (leaf 0x19a2744688b) (leaf 0xf15db256))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x7)) (.fork (leaf 0x1822c4568a9) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0xbbd702de)) (leaf 0x17e2dc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1c237c6789f)) (.fork (leaf 0x1422644b889) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x2023e440879)) (.fork (leaf 0x1822e45a8a9) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3543a8570ac1562884502a) (leaf 0x13de74282))) (.fork (.fork (leaf 0xea1cc32855) (leaf 0xd8daa248)) (leaf 0x1da374688cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(inc h 7 5 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(prev h 3 3 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 15, 63] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 85 [86, 87, 81, 69, 117, 21] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(inc h 11 5 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xfe1dc39857) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1f23d4728b5)) (.fork (leaf 0x17a2b45582d) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1ce394718c3)) (.fork (leaf 0x17627c4e89b) (leaf 0x10de14426))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x17e2dc4f897)) (.fork (leaf 0x17a2ec5583b) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x15e27c4888f) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x16e2d459893) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1d239c54869)) (.fork (leaf 0x1422744c821) (leaf 0x128649276))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x11e80c)) (leaf 0x1c631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1e2344668c9)) (.fork (leaf 0x18624c41803) (leaf 0x129822))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x2023f47d8ed)) (.fork (leaf 0x17e2bc4782f) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1ee3a473867)) (.fork (leaf 0x14227c4d897) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x2c4388390660c818c21022) (leaf 0xb0d5a2b2)) (leaf 0x1822f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1b235c64859)) (.fork (leaf 0x1aa2744a893) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1ee2e45b837) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1f63d4798d3)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1de1bc3382f) (leaf 0xd0d9a244)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 93 [94, 85, 29] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(prev h 0 2 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 55 [51, 23, 119] (by decide)),(inc h 9 3 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x104a07) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1ee3cc5b877)) (.fork (leaf 0x1622bc5588f) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1da39452865)) (.fork (leaf 0x17a2844e88d) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xce19431843) (leaf 0x1ea3cc5a8b3)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1be35c69857)) (.fork (leaf 0x1a228448889) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x13e25c0f817)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1e23bc678af)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13065927a))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x120810)) (leaf 0x1ca33462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x12b826))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x2023c470881)) (.fork (leaf 0x1822c457891) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xb8d6a236)) (leaf 0x17e2ec4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1fa3746689d)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xea1cc32863)) (.fork (leaf 0x1822e45b8a9) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1762b4558a3) (leaf 0x13be70280))) (.fork (.fork (leaf 0xf21d439865) (leaf 0x124818)) (leaf 0x1ba344668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 123 [121, 91, 59] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 2 4 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108a0f) (leaf 0x1de33c6588f)) (.fork (leaf 0xfe1dc33837) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x1f23dc798b7)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1e639c71863)) (.fork (leaf 0x17626c4581b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1762cc5583b) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1be3646b897)) (.fork (leaf 0x12223c46889) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0x15222414809)) (.fork (leaf 0x1762dc598a3) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1662ac51883) (leaf 0x12c651278))) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x11f80e)) (leaf 0x1aa334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1e6354698c3)) (.fork (leaf 0x11e23445883) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x2023fc7c881)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1ce38c63867)) (.fork (leaf 0x1be2fc4f89b) (leaf 0x138840))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xb4d62234)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1b23544c859)) (.fork (leaf 0x13e2644b893) (leaf 0x105e04406))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xba16c2684b)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x10213d) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1d22a452889) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1e61dc39863) (leaf 0xd45a1246)) (leaf 0x19e3346584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 3 (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 113 [115, 121, 49] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 93 [89, 85, 29] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(up h 128 [127, 124, 64] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 79 [77, 95, 111] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 1 3 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 29 0 0 (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 57 [59, 49, 121] (by decide)),(inc h 10 3 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1a233c66851)) (.fork (leaf 0x1021fc3783f) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1de2c45788f) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x115623444))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x1ee39c6b8c7)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ee35c4b857)) (.fork (leaf 0x16626c49883) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x1422741081d)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x2023c4778e9)) (.fork (leaf 0x16e2a4538a3) (leaf 0x133e604be))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x121892)) (leaf 0x1ce35c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1ba3646a855)) (.fork (leaf 0x19a2b44888d) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xea1742a845) (leaf 0x5a034)) (.fork (leaf 0x1822c456831) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1d239c728c9)) (.fork (leaf 0x1c22844f89d) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0xbdd742e6)) (leaf 0x2023045c8b1)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1722644a889) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x10215d) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1722d454839) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1131ab) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x12589a)) (leaf 0x1ba3346284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(prev h 3 7 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(bitC h 45 0 0 (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(bitC h 20 1 3 (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xf21dc2b837) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1da2b4558a5) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x13e2744d893) (leaf 0x10d613424))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x1ba3544e895)) (.fork (leaf 0x17a2ec5589b) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x15e2444788b) (leaf 0x12d82a))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x2402803004003004)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1822844e899) (leaf 0x13b846))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xc0d7a2f2)) (leaf 0x19631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1a233c48851)) (.fork (leaf 0x18622c41803) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x110a1f)) (.fork (leaf 0x17e2bc5382f) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x1ea3cc728e3)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1b235c6a859)) (.fork (leaf 0x1aa2644a893) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x1622b41882d)) (.fork (leaf 0x1ee2e45b897) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x13666527e))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x122814)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 93 [94, 85, 77] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(prev h 4 6 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1d239462865)) (.fork (leaf 0x1ba2844e895) (leaf 0x13583a))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1f62ec4d83b) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1be35c698c7)) (.fork (leaf 0x1a224446889) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x13a2540e815)) (.fork (leaf 0x1e62ec598a3) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1da3345686d)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0xc7d8830e)) (leaf 0x1ca354668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1141d3)) (.fork (leaf 0x19626c45883) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x2023e470881)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ce31c53867)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0xb7d68236)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1ba3546689d)) (.fork (leaf 0x16e27c4b893) (leaf 0x132834))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x20238440861)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1e638c59873)) (.fork (leaf 0x1762bc568ab) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xd5da4346)) (leaf 0x1da3346584d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 93 [77, 125, 29] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(prev h 6 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(bitC h 40 1 3 (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(inc h 2 2 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 10 6 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x19e32c6388f)) (.fork (leaf 0x1ee1dc39857) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1ea3945a875)) (.fork (leaf 0x17a2b44682d) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1e639c718c3)) (.fork (leaf 0x17627c4d88b) (leaf 0x110619268))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x1da394568a5)) (.fork (leaf 0x1f62fc5d83b) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1b235c69857)) (.fork (leaf 0x19e2bc4f88f) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x12222408809)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1d239454869)) (.fork (leaf 0x1c629451883) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xc4581300)) (leaf 0x1aa324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x19226444809) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1ee39c718c7)) (.fork (leaf 0x13e26c4b88f) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x11a804)) (leaf 0x17a2d44e83d)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1f23646a899)) (.fork (leaf 0x16a2744a815) (leaf 0x105603262))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xbe15c27847)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1f63dc79873)) (.fork (leaf 0x1622a452889) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1e61d439833) (leaf 0x123816)) (leaf 0x19e334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 59 [57, 43, 123] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 93 [95, 125, 29] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 5 6 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1e2344678cd)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x128820))) (.fork (.fork (leaf 0xb212422809) (leaf 0x2023e4748b9)) (.fork (leaf 0x1622bc5382f) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xda0f41680d) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1ba2744a81d) (leaf 0x114e22442))) (.fork (.fork (leaf 0xe619431843) (leaf 0x1be35c678c7)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1be35c4b857)) (.fork (leaf 0x1a625449883) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xbe16c0f81b)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1de33c5786f)) (.fork (leaf 0x10e1a5) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xe21bc35867) (leaf 0xcbd9031e)) (leaf 0x1ae33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x15a2744888d) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x5602c)) (.fork (leaf 0x1622b454831) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1e23a4738e5)) (.fork (leaf 0x14227c4e891) (leaf 0x13a844))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xbcd722e2)) (leaf 0x118a2f)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1be35c6789f)) (.fork (leaf 0x1b22644b889) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x2023fc4087f)) (.fork (leaf 0x1822e45a839) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x10d1ab) (leaf 0x13e675282))) (.fork (.fork (leaf 0xf21d432855) (leaf 0xd9dac248)) (leaf 0x1da3446684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 54] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(prev h 7 7 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(prev h 3 5 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(bitC h 20 1 0 (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 58 [60, 50, 42] (by decide)),(inc h 11 7 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1be344678c7)) (.fork (leaf 0xee1cc33857) (leaf 0x12681c))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1622b45282d) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ce39471863)) (.fork (leaf 0x1762744d893) (leaf 0x10e615428))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1f62f45d83b) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x19e2bc4888f) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x11620c05803)) (.fork (leaf 0x16e2d459833) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1c22844e891) (leaf 0x12964b276))) (.fork (.fork (leaf 0xde1b43584b) (leaf 0xc2d7e23c)) (leaf 0x1c632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1c234466891)) (.fork (leaf 0x13224444809) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x2023f4768dd)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1d239c63867)) (.fork (leaf 0x1be2844f897) (leaf 0x1378be))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0xb1d5c2b6)) (leaf 0x1822f45689d)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1c23646a8c9)) (.fork (leaf 0x16a2744c895) (leaf 0x103e00260))) (.fork (.fork (leaf 0xbe1742d81b) (leaf 0x1722dc1c837)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x15229c52889) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x108a0f) (leaf 0xd1d9c244)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 93 [94, 125, 29] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 37] (by decide)),(inc h 5 3 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(prev h 0 4 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 13] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(conC h 3 (by decide)),(inc h 9 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1021f43a85d) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x101147) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1622bc5582f) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x17a2844e81d) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x1f63cc5d8b3)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ae34c63857)) (.fork (leaf 0x340580a012223846010) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1de39c678af)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0xc9d8c240)) (leaf 0x1ce324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1b235469855)) (.fork (leaf 0x19a2444688b) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x5)) (.fork (leaf 0x1622bc48831) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xce18c23827) (leaf 0xb9d6c236)) (leaf 0x1fe2fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x16e27c4b817) (leaf 0x10960b414))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xee1cc33863)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1762bc558a3) (leaf 0x141852))) (.fork (.fork (leaf 0xfa1d439865) (leaf 0xd7da8248)) (leaf 0x1a23346288d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 87 [88, 85, 23] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(inc h 7 3 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(inc h 2 6 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(inc h 11 3 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1be33c6388f)) (.fork (leaf 0xee19c2b837) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x103145) (leaf 0x1f23dc738b7)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1da39471865)) (.fork (leaf 0x17a2744d895) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1f62ec5983b) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x16224447889) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x108133) (leaf 0x1da394668ad)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xc658523e)) (leaf 0x1ca354628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1e635c698c3)) (.fork (leaf 0x15623445883) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x2023fc70881)) (.fork (leaf 0x1622bc56891) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x1be27c4b88f) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0xb5d64234)) (leaf 0x1822fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1101d9)) (.fork (leaf 0x1ae2644b893) (leaf 0x106e06262))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xbe16c2784b)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1f63cc71873)) (.fork (leaf 0x1d22c454889) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0xd4da2342)) (leaf 0x19a32c6288d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 93 [89, 125, 29] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 3 (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 6 3 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(inc h 1 5 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(prev h 10 4 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1e2344678c9)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x15e2ac5382f) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1d239c718c7)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1368bc))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x1b235c6a8d3)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1a62cc49883) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xda19416825)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x2023c4778b1)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0xcdd94242)) (leaf 0x1ce33c63847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ba3544a855)) (.fork (leaf 0x15a2744680d) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x6a054)) (.fork (leaf 0x1622b448831) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1d239c72869)) (.fork (leaf 0x1822844f899) (leaf 0x125643484))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0x11d88a)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x2023846f8d9)) (.fork (leaf 0x1722844c889) (leaf 0x10c611266))) (.fork (.fork (leaf 0x10c15d) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1722d44c839) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x27c2f83f04007e0e81b01e) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1622b4558a5) (leaf 0x13f677282))) (.fork (.fork (leaf 0xf21dc39867) (leaf 0xdbdb024a)) (leaf 0x1da3344684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 8 4 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(bitC h 45 0 5 (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 31 [32, 29, 27, 15, 63, 95] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(inc h 12 4 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xf21dc33857) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1622b45582d) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x2023846c8a1)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x10d613266))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x17a2d44e895)) (.fork (leaf 0x17a2ec5983b) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x10b115) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x13e2444788b) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x610a212422843084)) (.fork (leaf 0x1101b1) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1c22844f891) (leaf 0x126e46274))) (.fork (.fork (leaf 0xf21a433865) (leaf 0xc05792f0)) (leaf 0x1c631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1e234467891)) (.fork (leaf 0x14622c41803) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x10ea1b)) (.fork (leaf 0x1de2bc5582f) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1de3a473867)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x11762744c))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x1d239c728e3)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1b235c6a899)) (.fork (leaf 0x16a2644a893) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xde19c17827)) (.fork (leaf 0x1722dc53897) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x16e2bc538a3) (leaf 0x13f84e))) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0xcf597242)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 93 [94, 89, 29] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 5 (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(bitC h 23 1 1 (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(prev h 4 5 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(inc h 8 7 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1de33c4784f)) (.fork (leaf 0x1021e43a859) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1da3a472865)) (.fork (leaf 0x17a2844e895) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x17e2ec578ab)) (.fork (leaf 0x1f62ec5583b) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1b235c4b857)) (.fork (leaf 0x16224446889) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xba1540e815)) (.fork (leaf 0x1e62dc59833) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0xc758730c)) (leaf 0x1ca354648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x10f1d3)) (.fork (leaf 0x15626c45883) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x2023e478881)) (.fork (leaf 0x1822c4578a9) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ee39c63867)) (.fork (leaf 0x17e27c4781f) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x11b806)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x10760740c))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1b23542c855)) (.fork (leaf 0x1722dc5a899) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1e638c69873)) (.fork (leaf 0x15e2b4558a3) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xd5da4246)) (leaf 0x1da3346588d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 93 [85, 125, 29] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 89 [91, 121, 25] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(prev h 6 5 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(bitC h 40 1 1 (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 10 6 (by decide))⟩,(up h 102 [101, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1de3446788f)) (.fork (leaf 0xee1cc2b837) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1da2b45282d) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1e639471863)) (.fork (leaf 0x17627c4d893) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1f62fc5d89b) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1b235c69897)) (.fork (leaf 0x19e2bc4788b) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x18620c21803)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1d239464869)) (.fork (leaf 0x15629451883) (leaf 0x13c848))) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xc3d802fe)) (leaf 0x19a324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ae354698c3)) (.fork (leaf 0x15226444809) (leaf 0xeadce252))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x2023fc7b8df)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1de39c71867)) (.fork (leaf 0x1be2844f81f) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0xb355f2bc)) (leaf 0x1fa2f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1b235464859)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1318b2))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xea1942a845)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x1f63dc798d3)) (.fork (leaf 0x1d22a453889) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1e61d439863) (leaf 0xd2d9e33a)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 93 [95, 77, 125] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 5 5 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(prev h 0 7 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 57 [58, 49, 121] (by decide)),(prev h 9 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1c2344678cd)) (.fork (leaf 0x1021f43683d) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1de2c4578a7) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x17a2744a81d) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x1ea3946a8c5)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1ee37c6b857)) (.fork (leaf 0x16625449883) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1fe3bc678af)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x10216d) (leaf 0xcb58f240)) (leaf 0x1ce35c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1aa34c62895)) (.fork (leaf 0x19a2b44688b) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x87)) (.fork (leaf 0x1e22c4568a9) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x14227c4e899) (leaf 0x12363f272))) (.fork (.fork (leaf 0xee1bc33827) (leaf 0xbc5712e0)) (leaf 0x1fe2fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1722644b889) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x2023f44087d)) (.fork (leaf 0x1822e45a899) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x3543a85d0ae1582ac5102a) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1ea1d439855) (leaf 0xd95ab248)) (leaf 0x1da3446688d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(bitC h 53 0 0 (by decide)),(inc h 7 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 19] (by decide)),(prev h 3 4 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 85 [86, 87, 81, 93, 117, 21] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 58 [57, 42, 122] (by decide)),(inc h 11 6 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xfe1dc39837) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1da2b45582d) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ce394718a3)) (.fork (leaf 0x13e2744d81b) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1be17c2d857) (leaf 0x1be35c4f897)) (.fork (leaf 0x1f62f45d89b) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x19e27c4888f) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1822844e891) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xde1b435863) (leaf 0x11e88c)) (leaf 0x1a632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x1a233464851)) (.fork (leaf 0x18628c41803) (leaf 0x1298a2))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1de2bc4782f) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1d239c638a7)) (.fork (leaf 0x14227c4b88f) (leaf 0x13783e))) (.fork (.fork (leaf 0x10a163) (leaf 0xb155b2b4)) (leaf 0x1822f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1b235c4c859)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0xee1cc1b833)) (.fork (leaf 0x17e2dc53837) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1f63d479873)) (.fork (leaf 0x1ce2dc53827) (leaf 0x13766727e))) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0xd159b244)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 111] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 93 [94, 77, 125] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(bitC h 48 0 4 (by decide)),(prev h 0 3 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(inc h 9 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1021f43a86d) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1de2c4578ab) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1ca31452865)) (.fork (leaf 0x1422744681d) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xce19431823) (leaf 0x1ee3cc5b8b3)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ae34c63897)) (.fork (leaf 0x1a22c448889) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xee15c1b817)) (.fork (leaf 0x1722d452895) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x120890)) (leaf 0x19e324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1b235469895)) (.fork (leaf 0x13a2444688b) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x20238460881)) (.fork (leaf 0x1e22c457891) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1ce1dc33863) (leaf 0xb956b236)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xde1ac33863)) (.fork (leaf 0x1822e45b899) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1762b45588b) (leaf 0x13be704de))) (.fork (.fork (leaf 0xf21d439855) (leaf 0x124898)) (leaf 0x1da344668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 115] (by decide)),(inc h 2 5 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x19e32c4784f)) (.fork (leaf 0xfe1dc2b837) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x1f23dc738d7)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1da394718a5)) (.fork (leaf 0x1422744d895) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x10aa13) (leaf 0x1de39c578a7)) (.fork (leaf 0x1f62ec5989b) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1be3646b857)) (.fork (leaf 0x14224447889) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0x19222424809)) (.fork (leaf 0x1762dc59893) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x2642c81d0360680cc11012) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1c62ac51883) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x11f88e)) (leaf 0x1ca334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1e635469893)) (.fork (leaf 0x13623445883) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x2023fc78881)) (.fork (leaf 0x1622bc568a9) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ce38c53867)) (.fork (leaf 0x1be27c4d81f) (leaf 0x1388c0))) (.fork (.fork (leaf 0xda19422825) (leaf 0xb5563234)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x3b03e0700d91ac3504c058)) (.fork (leaf 0x16e2644b893) (leaf 0x106605262))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xda1ac2684b)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1f63cc718d3)) (.fork (leaf 0x1722c454889) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1e61dc39833) (leaf 0xd4da2246)) (leaf 0x1ba334658c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 93 [89, 77, 125] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 25 [26, 27, 29, 17, 9, 89] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(inc h 1 4 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(low h 108 [107, 106, 112, 124, 76, 44] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 57 [59, 25, 121] (by decide)),(inc h 10 4 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1c2344678c9)) (.fork (leaf 0x1021fc2f83f) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1de2c45782f) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1de3a4738e3)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13683c))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x1a233c668cb)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1a626c49883) (leaf 0x130830))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x14227c1081f)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x2023c4778d1)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x13466127c))) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0xcd593242)) (leaf 0x1ce35c678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1b235462895)) (.fork (leaf 0x19a2b44e88d) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x5d03a)) (.fork (leaf 0x1e22c456891) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1d239c728a9)) (.fork (leaf 0x14227c4e821) (leaf 0x125643274))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0x11d80a)) (leaf 0x2023045c8a1)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1b22644a889) (leaf 0x133836))) (.fork (.fork (leaf 0x10615d) (leaf 0x1da3345688d)) (.fork (leaf 0x1f22e45a899) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1171ab) (leaf 0x13ee764ea))) (.fork (.fork (leaf 0x105175) (leaf 0xdb5af24a)) (leaf 0x1da3746684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(inc h 8 3 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(bitC h 45 0 2 (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(bitC h 20 1 5 (by decide)),(prev h 40 6 (by decide))⟩⟩,⟨⟨(bitC h 57 0 2 (by decide)),(inc h 12 3 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xfe1dc39867) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1f23d4728d5)) (.fork (leaf 0x15a2ac5282d) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1e639c728e3)) (.fork (leaf 0x13e2744d88b) (leaf 0x10de14266))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x1ea3545a895)) (.fork (leaf 0x1f62f45d8ab) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x19e2444788b) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x640a813024043084)) (.fork (leaf 0x16e2d4598a3) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1d239c64869)) (.fork (leaf 0x1c22844e899) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0xc157b2f4)) (leaf 0x1a631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1c2344668c9)) (.fork (leaf 0x14624c41803) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1141fb)) (.fork (leaf 0x15e29c4782f) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0x1ee3cc738e3)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1f23646b8c9)) (.fork (leaf 0x16a2744a893) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1622bc1882f)) (.fork (leaf 0x1722dc4b837) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1ee3d479873)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1de1bc3582f) (leaf 0x122894)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 93 [94, 85, 125] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(prev h 4 7 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(bitC h 60 1 3 (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 55 [53, 23, 119] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x102a03) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1622bc558a7) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1d239452865)) (.fork (leaf 0x1422744a81d) (leaf 0x1358ba))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x3e85f0bb1642a84d03a) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1be35c69897)) (.fork (leaf 0x16228448889) (leaf 0x12f82e))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xbe15c0f817)) (.fork (leaf 0x1e62ec59893) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0xc8589310)) (leaf 0x1aa33462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1181d3)) (.fork (leaf 0x1962ac45883) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x2023e460881)) (.fork (leaf 0x1622bc54831) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x139842))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0xb8569236)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1ba3546685d)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1328b4))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xda1ac32863)) (.fork (leaf 0x1722dc5a839) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1e634c59873)) (.fork (leaf 0x15e2b45588b) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0xd65a5348)) (leaf 0x19a32c4684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(low h 93 [95, 89, 85, 77, 125, 29] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(prev h 6 7 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(bitC h 40 1 5 (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 2 3 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 10 7 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1be33c6584f)) (.fork (leaf 0xfe1dc33857) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1da2f45682d) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1e639c718a3)) (.fork (leaf 0x17627c4d81b) (leaf 0x110619430))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1f62ec598ab) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x19e27c4780f) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xee17c2b847) (leaf 0x1322240c809)) (.fork (leaf 0x1e62d459893) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1e23b4728cd)) (.fork (leaf 0x15629c51883) (leaf 0x12be50278))) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xc4d82302)) (leaf 0x1ca324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ae35469893)) (.fork (leaf 0x1922a444809) (leaf 0x12a824))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x2023fc7e881)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1ee39c71867)) (.fork (leaf 0x1be27c4d897) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xea1b432825) (leaf 0xb4561234)) (leaf 0x17a2b44e83d)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1f23646a859)) (.fork (leaf 0x1aa2d44a815) (leaf 0x105e04262))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xee19c2b847)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1722a452889) (leaf 0x140850))) (.fork (.fork (leaf 0xee1cc31833) (leaf 0x123896)) (leaf 0x19e3346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 93 [89, 85, 125] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 59] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 5 7 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 18] (by decide)),(inc h 1 2 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 57 [59, 49, 25] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1a233c66891)) (.fork (leaf 0x1021fc3785f) (leaf 0x1288a0))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1de2fc588af) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x17a2744681d) (leaf 0x11562326a))) (.fork (.fork (leaf 0xe619431823) (leaf 0x1de39c678c7)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ae31c4b857)) (.fork (leaf 0x1a625c49883) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x114a27)) (.fork (leaf 0x15e2a4538a3) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x121812)) (leaf 0x1ce33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ba3646a895)) (.fork (leaf 0x19a2744888d) (leaf 0x12c828))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x5702e)) (.fork (leaf 0x1822c456891) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1822844f89d) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xde19c23827) (leaf 0xbd5732e4)) (leaf 0x2023045e8b1)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1422644a889) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x17e0fc1b82f) (leaf 0x1f23d4798e5)) (.fork (leaf 0x10f1ab) (leaf 0x13e6754e8))) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x12581a)) (leaf 0x1a23344684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 19] (by decide)),(prev h 3 6 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [27, 23, 95] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(bitC h 20 1 1 (by decide)),(prev h 40 5 (by decide))⟩⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1a233c6388f)) (.fork (leaf 0xee1cc33837) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x17a2b45282d) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1e6394718c3)) (.fork (leaf 0x1762744d88b) (leaf 0x134838))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x14227c4e89b)) (.fork (leaf 0x1f62fc5d8ab) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1be3646b8d3)) (.fork (leaf 0x15e27c4788b) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x12620c09803)) (.fork (leaf 0x1762d4598a3) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1f23a4728c9)) (.fork (leaf 0x14227448821) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0xc357f23c)) (leaf 0x1c634c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1e234466891)) (.fork (leaf 0x15224444809) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1d239c53867)) (.fork (leaf 0x14227c4b81f) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0xb255d2b8)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1c23646a859)) (.fork (leaf 0x1aa2744c895) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0x20230440841)) (.fork (leaf 0x16e29c4b837) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1622a453889) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1021c436831) (leaf 0xd1d9c336)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 93 [95, 85, 125] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(inc h 5 4 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(prev h 0 5 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 56 [54, 64, 24] (by decide)),(prev h 9 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1021f43a83d) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x104147) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x17e2c4578a7) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1ba2844e81d) (leaf 0x11462126a))) (.fork (.fork (leaf 0xd619431843) (leaf 0x1ba354668c5)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ae34c4b857)) (.fork (leaf 0x12e25449883) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xba16c0e81b)) (.fork (leaf 0x1ea2d452895) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1de39c6786f)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13e84c))) (.fork (.fork (leaf 0xda1942682d) (leaf 0xca58d240)) (leaf 0x1ae33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ba35469895)) (.fork (leaf 0x15a2744688b) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x85)) (.fork (leaf 0x1e22c457831) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0xba56d236)) (leaf 0x1fe2fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1c237c6b89f)) (.fork (leaf 0x13225c4a889) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x2023c440871)) (.fork (leaf 0x1f22e45b899) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1762bc5588b) (leaf 0x13d673282))) (.fork (.fork (leaf 0xfa1d439855) (leaf 0xd85a9248)) (leaf 0x1a23346284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 7 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(inc h 2 7 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 23, 95] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(inc h 11 4 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1de33c6388f)) (.fork (leaf 0x1ee1dc33857) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x109145) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1ca38c52865)) (.fork (leaf 0x1ba2744d895) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x1622bc568ab)) (.fork (leaf 0x1f62ec5589b) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1b235c63857)) (.fork (leaf 0x1a224447889) (leaf 0xfc5f125c))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0x13a2340e80d)) (.fork (leaf 0x1e62dc598a3) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1da3946686d)) (.fork (leaf 0x15a2a4528a3) (leaf 0x12de54278))) (.fork (.fork (leaf 0xe21b435865) (leaf 0xc6d8623e)) (leaf 0x1aa334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x1e635c69893)) (.fork (leaf 0x15623c45883) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x2023fc60881)) (.fork (leaf 0x1e22c4578ad) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ee3bc73867)) (.fork (leaf 0x13e25c4781f) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0xb6565234)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1c23746a8cd)) (.fork (leaf 0x16e27c4c897) (leaf 0x106e0640a))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xde1ac2784b)) (.fork (leaf 0x1822e45b8b5) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1f63cc69873)) (.fork (leaf 0x1d22e454889) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0xd55a3246)) (leaf 0x19a32c6284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 93 [85, 77, 125] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 21 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 6 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(inc h 1 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 24 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 10 5 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340680b) (leaf 0x1a233c64851)) (.fork (leaf 0x2022043c841) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x3f43f87e0fb1d43685d07a)) (.fork (leaf 0x17e2bc5582f) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x1ea3cc6a8d3)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x15a29416825)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x2023c4768b1)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0xce595242)) (leaf 0x19231c62889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1aa3144a855)) (.fork (leaf 0x19a2744680d) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x79072)) (.fork (leaf 0x1e22c456831) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1c22844f899) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0xbf57723a)) (leaf 0x18e31461883)))) (.fork (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x2023846f8a1)) (.fork (leaf 0x1b22844c889) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1f22e45a839) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x10413f) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1622b45588d) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xf21dc39857) (leaf 0xdbdb035e)) (leaf 0x3b06e0d019a3104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 38, 70] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(low h 125 [126, 127, 117, 109, 93, 61] (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 8 5 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 4 3 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 92 [90, 124, 28] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 30 0 1 (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 59 [60, 57, 43] (by decide)),(prev h 12 4 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x395c7618e431cc63b3472a8e6f1dae398473d8e6d1d0e39e474b8e831d4e3a4c7598ea31d823ac47658ebf1daa3b247718ed31dd63b7c18e4323821e0c8a1b6c1a3061a1f543c9880486d7203c40a880286cf200459d87fe86cb3bd40ec8ef6824b0494093861886bf15945878566863b3bcc774831c86b73aec4d28ebc86ab1d0c284853c86a303e40c7434b94f606340de416382c629da1a4c74f14f10d1e088813103450d06419883515150cfe29e8b0f0a750cce3a78a788657044c18681a302aa1ffa194c8eb05a90c8e0aa81a28643209c59d8824863f070453d41bd837a29ea18ecefb1de23c0c77c8f0d1e023c547858f1305910c6e0d1830d0f5e20b2179ca7702360efc0ad424384860bca18bc2b70566068218ac9af02bb057453b431390522cdc416430d906e20c40d1430188f220dc40242fb8672103c1ef42f9917e230c0d142f3847a061a175c32d068e284c17542ef88260f7a175c7a312f224c2167c85310ae063a166c3f30d650b2e11f822c85933c5c793421d843a35ca163c21d1ae10b0610e8d6e857708746b642af843a35aa0f1c1e319050a960f18c808523078c63f428183c631f213ec1e318f507de0fb8c7484f707dc639427983ee31c213bc1f718dd09ce0fb8c6c83fb07f462a427183fa314a137c1fd18a109b60fe8c4e84d707f4626426380163112130c20b17e5097e1058bf084bb082c5f7425b84162fb212cc20917c908d60fc8bce846707e45e6420384062ef2118c203177508161028bae841b08145d641f1973e08340f88b90845f08345c6410594da041204bca71012d08b617082d4845716042c18a8a84531e844bc893284471e844bc87d2843f36143de8d86843b359c0008d6882b7056c53b411d94e2172c08e421b80f601d2103cbc5178e07fe26a8a7883fb31240d78c4a83ef31a42e58c6a83d3315c55f8c5883c731dc0e68c7883bf30dc61a8ab91819036606c8c208017002c6188c2103c2002c104820b1862077c5f18bf3180a002c10581f91862077c6198c19183630346008bf104362f7a0f0cbf7156e2fe20efcc2117aa2aa45eb400b843a078c1058bf504122f9c1038bd304062f0c0ff81e103d207dc0fe81df00163c947918b528017002c5b041df83be2dba0fec1fd16f107de0fb8b8683d307a45cb41e183c22e9a0ffc1ff1769078e105820903f2080c1028c0918162fe45f98be317ca2f5c5e78bbd175e087c0f881e3171e2e445c58b7f01b62df210fcb9f0aaa2e6a10ec20b041207e460e8c1f181a08646028bf317ca086e5e68bc5154a2f1a10ccc0d17ee2ac45fc420d841a2dec0d38b7c841b078c5bf420b97d206d45f5420983f2081c5e841f98412082c0fc81f103c62e845d18b9b171e2e445c58b7f017e2df2105c205176108261018bbe840f081c10281ff1765081e1018bc0840b2ea40018baa84072edc0d48bb883ff07840fc8ba483c307a40f08b9483d307dc0f48b8483ef07f40fb8b7683fb07f40ff8f231e422d420ffc00b16bd07f60ef8b6c83f307840f88b9283c307a40f08b8283d307dc0f48b7483ef07dc0fc8f211e3e2d3a0fcc00b16b907de0ef8b6a83e307840f18b8083c307a40f08b7283d307a40f88f1f1e3a2d320f8c00b16b507a60ef8b6883c707845b881e303d23c6c78c8b4883d3002c5ab41e383be2d920f0c1e103c63c7478d8b4a83c7002c5ac41e196ce077e5388b62801729b45aa400980122bd400541db80122bcc00541d980122bc400541d780122bbc00541d180122b94005400780122b3c0054005800a2a6c00341cd800a2a6400341b5800a2a5c0034003800a2a54003400180022a4c00141af80022a4400141a980022a3c00141a780022a3400141a394e629bc54341a194e229b4542418f94de29cc541418794da29c4540418580162984004418180162974004417d8016296400441659206002a0acc7cf000d055e3e6800682ab1f2400341518f8e001a0a7c7c3000d05363c58002828f1e0c00141458bbe001a09bc5dd000d04d62ed80068267176400341318bae001a097c5d5000d04ae2e88006824f173c00341258b9a001a091c59b000504862cc80028233165c001411389fe001a088c4fd000d043e27d8006821b13e4003410b89ee001a083c4f5000d0406279800681ff13c400340fb897a000a07cc4bb000503d625b800281e712cc00140f18952001a077c4a5000d03b6251800681d7128400340e7893e001a071c49d000d038624d800681bf126400340dd88ca000a06dc45b000502fe22c80028173001c22b80048143001c22a8004813f001c2298004813b001c22880048137001c2278004811f001c2268004810b000c224800080ff000c223800080e7000c222800080e3000c220800080df002421f800a80db10ec004406b885a0022034c42b0011019e1e7800880cb0c840044063863e0022030c31d0011017e106800080bb082c000405b8412000202cc2050011014e092800480a303d4000404d813e0012025c09b000901260398000808701b4000402d80ce0012015c065000900a60318004804f00a40004025804e0002011c025000100860028023000d007e0028021000d0076002801f000d006e002801d000d005e002801b000d005600080170005004e00080150005004600080130005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0xfee6d087d91b450fe672d88fb1cb90fde75e899f1d750fce77381991dc90f7678381db1e11098678780091e21097e1198c0704c20f641048be28467097c1ee820704650f761ec8bde87b716bc35943d997aa13b45eb43d79ba237946f38dd71bb2372c5708dc287ab068c0da81a0879f0894123820e87971e7c40443c991c6237c54543c783320f921dac6e30dc20c321c2c84315150dd6412882f09160d240d1883d15150d2641d834886cb133435e435b8d7229e21a4c84103450cce4408a7c863b1ac453c4259811a068211ac3e314fd066650a8a78824715a404b811f8aea068a055c0ab015e061a079c3450686061a074c3a107522a2204cc84b10a2068a04bc56901fe1592036c88314f901a62c5858d1515018e4bd897712ea25e40d185850b0e2a2a01bce9f12fa3a8201ac8d311b2068a019ca7b03d60702018ca77062a0f1c016cac102bd00ae1868802804f330466b4019804a009c00c82d28053137c36b402395fe15ba00cc025006200cc0138035003200b46eb801d1b2600a401580370006008c0d38333012e33ec65d8c91190a30d413181fd17ee2e640f88205040608d412c8261180a303460c820717962f8412f8c01182a30bc620827118ce07dc0f18c8f19462e2c1178b9d041a08c45e48bdd04ba2ff46088c2b187e09bc632827b054a323464f8cb9199a2f545ec825b17f6303c6138c3b04da318413c82911916326c65b8cc919c632a46588cc519be33e46858a7514fe26741a481351a22348453b8375078229d453f899d06520d9c1a4812f026a04941e58a7b079e1e6c034811f0ede2c240de83c914f2066450e84150b52131c0c7812300c501a653a8a7f133a0d24092832306520d9c3cd8135079e349c53d821f1d1e34440978cfb06b6324465d8c851a9a0264272818f0b3e04840918c590c32334c1da8c5d0ce2336c5168a1d082a09dc67a82811a0e322468e8c97195a330466b8cf11a063464031806d01d207746108c23187209ac62d827304fa321c64a8cab197e33546768cff1a2a01a42698a7880d33c446ad8e1703fe23ec72e83671a7a39446d781d706e629fc53e8e031dda39d47578ea11dfa368418282ff1b8601a41968e7f0f5224d46ba83f31dca0a1414182b9056a0b8c7168e3f1e0e2a2418e83b91d8901a653f8393072a0f941dc806906c9026653d88fb06ce1b6c04c812101e606f40c780e9028e0e141af43d386720ef41c9437b911629f208ec32702390d961f58a8880c729d41a486190ce619c447d8135062a0d9453c86b90f7a134c53e82a700c60ae4507837a879f13ac51783c8879729d44ce83670ec217a41e584e50f36063a1e5c6db0d0a29e21e4ca7b0da61b5408f819903790f0619c832b877e0e4a04bca75133a0dd4194809706ce1e840d1410f821e0cac29d43bb837e29ea1bdc34106f62a2a1dbc96b166e25ba09ac13514e90ed653a8125026a1b621d9c5a50b390e6e423837a870f0e4c573839686ef152c2aa854483af3b3c0eb8ed086972b240df4333806600d4018802b006e009c0118025034e0ddc53b8a7500062674194833302360efc0af433394ea29dc199834b158207940af8a7b135e0394085839a869729fc53a833302c60d2c18a85cb01ca042c1c34377804a00c40198a75066600dc0138377067d0ec653d81e506950e6e1b38387024a1e840d1438b865a0f921c3c36714ea1e840d1812f064617a40a3818f098e29e21c1ce2b057238b21c0ce9f1d42261c4c481a286f715e448243799bfa384a1b9ce6703a239a214dcef105350dbe19c83de86d70cb41f041478f6e051c4b64365864604944b64019804a009c00c82d286170d9477d429b86ca3be20f7c36f14f906ae4bb89751515047e3b481ef14f504761f883e481cb1d0c284853e80330c2c00c409983320e2453c4097899a29e200cc025004e00d41bb829b14ee0de4276803314ea00ac01b8023000629fc4ce83670f420dec0d18019077e0ce40af815d07be172c0d58a790ee21a341c44019800600d401b8023004e29dc0128377006629d44ce83670f420de41bd81a301ca13b4015801b002e069c007800d06e60e1c53d834903ca07bc0928323025e025c1af809906d6006408f811d02be0f1c4b6812307010dce001803514fe00dc0118027004a0ddc0198a75133a0d9c3d0837906f6068c07284ed0056006c00b81a7001e00340b1831507060dca1c4c6e10db50e1e1b38a750e861da40928323025e0d7c2f4836b070225b41c2c8191026200a1b9c34b06e50e0e2e5836714ea1d0c191812f0bd20e044b687b7031e131c53c4381828e063c2638a7886f7133453c437386e6025a097ca750c3a04bc30d432386f629d2087c10f064504d609a81310c310c8e19181a2824b049453a437f8a0a12fa1bdc137026618621bcc0330062009401b8a75004e0ddc19f874f14f10dde47582d486eb0ca41a4833e86470c8c0ab87fe86e7047404c83cd023d0dbe1438ad305110c761b28d371a6635246a38d571aaa35946b1821d058e360c6c08d911b1e367c6ce8dad1a5e36ac6df8d451b7634ac6e98d531b9e35046f48d611bca35441608dff1abe35fc70982bb1b1a389c6bd8d9b1c76362c6d48e4b1b3236dc72c8da71b9639946d98de11ce2371c6fd8e7d1bba383c7458df71c463a6c7058e371d56387c7238eb71c66)) (q (ReplayFast.packedGroup 6 0x33b21cdc27d0806336213ec26b07ee330a135c26704fa32ba10dc1a90435099e139826b1931074647081d107350996133883f108a09941ea43cd8eea17ea13dc9b70bf1080652288dc810708040414109879a04220f8c1f104f508360f88c25041a0f7c61e427383e209cc1ee8c2683af075c1f9446183ae118222ec45d08c1128e74e8eac89433a74755449f9d363aaa24ece7d1d19126e73e8e8a8933392c16344959c5238f2249ce271c79123e7148e3a891b389c71d44899bfa3852243cdff1c2512166e98de8890737546f444819baa37aa23ec2911b7d087669b821c88df34e410e446d9a1a3482235cd0b1a4111a66868d2288cf338467b446599c633e2005c00b199d0a960058ccc84f7309413941f184f607c45ff427b97f6304a130cefd04c109c677e8f02815302a465b422f815232d2005c0a9001632e2101c22f193502a62328271054a09ec054820318c911961178ca088c708bc64e42619e020982185cef306150fce77183f288c33b841f9441f9dbe107a22fcedd083d075e75c81d688bb3adc0eb43d99d6a0f621fcceb307b10f2e75883ca858f396416342c19cae0b021b9ce5506e60fe4730437386e639b222dce0508b337bc22bcddb081737141fec21f1b610a466c182908503360414042799afe09e21fdcd7b04ed087e15783fb07fa35e410f8d8887fb0ff46cb43fb87f6369210ecd49043909b66a3826c84b7351412d44019a8208c2157c455055e100469f840b1a9d10062008d5c88ab34a4229cd1308a333f4227cce9089b3354201ccbf07ef32ac13ec26b192909ce61d820c84d70f7c1fb827d04e6316c61c826a87ef321464343df98460f765fd8c0e840f2e2c10342c99712081a130c2c904c20f74786426184c23c52164c2c907be0f7478543df84c23c4a0ebc1d71d9a0fdc76141d783ae3b5a1ecc3d91d960fdc76043d983ae3b521e5c3cb1d920fdc75f43cb83ae3b4a163c2c707f23992163c3731ce10b0616083f91cc50b061b98e6e85770aec1fc8e5e85770dcc735429185220aec10f8d9085770ff46cf429187f636b2140c2810522087c6c7429187fa3672140c3fb1b5509e613c8281043e3632140c3fd1b3509e61fd8da884ef09dc13c821f1b1509e61fe8d9884ef0fec6d3421d843a09dc2058d5684ef10046b2426d858e09b42058d5484db10046b1425b8582096c2058d5284b710046b04231857608c42058d50846310046af422f845e0a440548c5f04f108be6428c8a841b0834140827704da3172106cc851911081e12d83d9040e08c4106822f08050e162d88a7886eb3b144d78ec686931b7c37186e50dc20dd43d881a3091620a41a4838487931b7c37186e50dc2068c1e483ca81cb29fc20683de807f00ec01e803f01c90f9647d82d6879f00041e7438b94fe0fc41c543b394fe0fc41f24075835e0eca034c1a9012601d2031c97512ee01a4031444b835201ec03a444991f60b4a1bfc1a906fd111e1778a7e8447001411142fb85f629fa155c2a915ae0aaa222c53f160a1512221ca790d762c1c35c444187ca29fa21fc3df14fd10f61f28a7e88771adc53c44398d6a29e2003c0070ef90a0e1418a7c886f00043c84435800a1f4a0edc1db086910ce3968a7a836b06d42814431911229f2217c88514f9083e000820e885b221c53e40f7835e03da142c28514f90a1e1438a7c85170a2c53e4289851229f2215c1cd0bc110a60d48074805f069c017415f82be29da0a0c14114e904ee09d8a74827b04f453a413f827e29d2213c1af0b39107630c8a7487c3186c53a426f8d6629e212ec3e114fd070e0e18a7a8383070453d4205835212fa0f0c73114f50026004843c808f011c2408a74815309bc0548c3f186a15ec61b40a9883a097461081e104ba308420e80a9040a304c5fd825b07b2081c118820d080608bc5c48a9f171507866068c1103c20812054cbf701522fe209cc13914e9091e123824d030d109605d80b7030d108e39e84d30a8103960728a7488430cc40c3440388062e7212ec25d18510fce1f98eea883f0fcc774441d84ba30aa103c20717910f661ec8bd8883729e4268841994f21b8c35b44179a1e1b9c6884415874e26bc1928398882338ac4628e2c881f11fc403440b9a9a1dc46a544079a3a343c5668d10880b375c41c8dd886230b4c55782d8856b0efc11942b194fa0b841454263861a0f2c0d1416182c229da12fc2d715b20b4a119c39915b60e4a10cc3c50739082e53d81cb077506fe53d81cb037e08260cb8195030d07f6187831103f313ac2b241f7834e11a20f4ca790d762c5c35b405f8b4e1aca028c05100be061a0f1c5c10dc21b5206cc2b505622a22005c1e9080a078c0fb820318ce07f412f8233001607e4104820b188a30d46238bf7043203645fc8c370a362f1a06ccbcd17ca03645fc8c370a922f5a06ccbf317be2fc46038c1901b230b2119c2331802098c0ef8c1484bf098c0ef825f183230bc0058c46880b321464741e9994a328c2028c9103d2324a202c20318c609ec1528271990a3232101c271080a0974617820304be306a202cc4304ba30a46108c41186e2aec61a425d8406305c60a8219040b07c45fe420383e208cc60141f184ba10142038203040a100c0f84407840e2f2a202c3d917b5100e5cc8497173510066ac80071ab50ff66c980051b29) (q (ReplayFast.packedGroup 6 0x81c1ee8d308503073c140447d839e11f2117c2c9045d18fe164820284cf081c164826681530b2405442318592073c1038230843f081c16481cf043d1136164820708990f56164820707a90abe10381cf05920aba13bc2070592073c13b8df087ef081c16483f687bf0b2410383de84fb0b24103827c84d70b24103826a84e70b24103827283bf0b2410381de87370b24103839b1a09119e005846688cb002c232445d86ea11720ebc37503ad11861ba846087b30dd41ec43f986ea0fe224ec5fd0939126e2fe849a858317ec16042c78bf63934163463d8bfa39e231dc5fd1cf518e6286850f031d18de6728cee8c6b1bf437c81a28c670c14169463194f21a14317c6e303d118b60d184bd0f6225b2315c9af072509163db82448c530efc08b815a84cb375c1328dd88c4f0b9416b462594fa0b940f7457b986e15ec61a462397ee142c5fc462194fa380c1c185c28c3f29ec30ec1e50385186e01b8ea68c331d3c1f040659d3e01947504617840e0b2413e8ca88c2b0eac308c39515d60e5a307c6d3164a1b420f8c7610d3607c2306c7d50fae063a305c68d14f1182611f82e905a9181e39d8a788bf31e7449742a591f60b4a005c2c9054a181c65386050bf2002a303c22f001518162de8c908bfb39cc4868e748593315c1c28c58840f081c23f82c88bf739444758e4e8bf3080c05445f58166162a10aca7d09a22364199411d94fe103408e4065932a264c0d1406180ca0184154403394f60294019407d80fa08540d045f38f261eb421b40db807200ba05fc0db017e15922f7c56b01c215922f6c1ff09a60a2229ac57508ee14d4581853e8af315dc2bc8a8a89bf15cc26f856e86f72c141bd44d58bc22c0c26a45e78346122c091404f8ae6137c2b540198032013c01745e5860a23ec186859f09b50dfe272837e8bc71d3c23d833e89ab29e437084d48bc329e437085ad06b5054640181511001177e3aa831e826309bc098843a807b00f4017435f89d60d7a044c7b7031d01de044807687cf0ffc1f483e68bbb29ec0e5831e8bb70e9c1ca45d98492175e18283108b3b0c342ce45899bea384471185888bab0c340d187a11011166e2cd88088ba713ac36e4087810e01da2e8c39f1511173e53d81e5037917367498ea282f732ec0bd8cbc8b9332a41f945c594f21b8c268820c8b87382c2dfce1f1c65083653c8439162610ea014c30d076a00a20f8c4e50da1077e0f881df04190ade65d8675197901f653e807d056e07ba2deccbb02de32f22dcce2b058a38b22dbc041056516d613882608b67339c67740359c5600d4716424b8dae04ac36842458f3210da0c5c24b048a061a0c4c1890316061a2d8c829166a20aa2d2ca7b03960c7a0e7cd750f5235da0e4c1cf03922a222cfc8fb09160c4a2c4c495094e1264723849b058216222cac6df0b2916760d182630f3e166e57d88068b3316b44bd892c8a231b84288459782660d6a2cac6e51515164e70785919c4638da03bc0770851163e1248524848329ec0f581bc847702cc17482d5048208ec104458d861a068c3d7882e8b170b9416a4589893e39ec2c185879d0e161674b8ea68b0711741fc830b08be09c414d8260806700cc53d458181ce03c42b34033839600ca2bfc6e30345158e37181b48ac307b4544455d84960914104455b85ae2b7416a455999de340a2abc67d083915564018b2f100915261df83928a87131c102453981660b9416b4537925e04cc49b40ef900203bc404453588ee15d42a145338ae613842b54531874e0862036ca7d0f4a284c036452f88f62674400452d91ca11ec269874f0a79149e53d81c903ba0702292c3c507250436137810d06b5148e2b984cd0a81147e25e84d8834b067c0d2815a8a3b02b405881868a3726bc1cb45198326064425545118b821b62281c18d02ed14064d78396856729d409d8abd0281085653e821505660a2a27fc7a3125913f6486839483ef11c40fb44fb8612029c16d44f9878229da27bc5eb0bd2063a27ac47303ed13ce08b80f689e3073418b44b1884a12c2080c101022215aa277ca130f4a24c203ac5e900e9137626785730a810e262e0838889b7068c18687b1105d136649b89350f4216b40d144d7876a0c3426ac5ad08711316484890b031d130e3cd843689830e941ca44bf89be1b8c257c6db163a1b5a0bbc0b3095d05c60b88177062d12f64bc897b034500b653b802d02b900ee11f80b10075108619784208977084410744b9807202c4017411d823a29fa25bca7f082610fc25ac1930322061a109c213041d045608a80f68967059c0b581a089630c2416d44af83ca072c0e2403b807600ba256c51304090bd617a88e714f912ae1278251030d12a63da8436894f38dc71c83831c3e380470544a59d023a5215dce771ca60aea22dce2f1c8111667038e2088af381c70d44559bba37c210fc21f1b8d114e6d98dc6880336cc6e643fb88020fea228cd151a55113e68a8d30889b0e6c67f440b99d633fa201cceb1a0909f613e8cd684cf099c65943fd992e32ca1fbc26719590fce64b8cac855f0abc22d8e1c855f0abc22c8e08855f09dc22b8df284ef08c42058dde8463087c1fe8dc8843f087c1188277055e35f210fc21f1b6908c61ef823108aa350a1efc3dd08a634b21eec3d508a2345a1eac39b089e34021cdc39b089a) (ReplayFast.packedGroup 6 0x2e386800b19c233e2185c71506150a6e38a829a8e8f37b46fa47458e1a33723a0c70d19b51ce66f68df88e6f239423f853c80db239403647338f62136c57f882a8e63008c2b5472f91ea1244412472d94fe0fa41ff843c8e5729fc21e8acb04b91ca629e851705a51c9e284811f0a8d1c9616a8ab505b11c7e475853c8aff1b842bf4533884a0b4a13bc30905a508c628488f50a66179a0c4c70d1bda188c118845508b609da0bbc18902ed1c7668d8ce70815194e32981408e371c3431183f7004e181413e47198816113e227825a875f29d407e83af0271116e22d8dc28e2b3bb45188eee88cb1c3466e84648e27342420346ab94f220c441b830d099a165e389854482e71dc40dc843282e305c40b980d88a8b150457c8544828b05142cb43478d56108c29e80eb068d1c4e13783470875045607e81148e2329f43cf86f48e1b33443058cd28e170eac1ca470994fe0fc412e470794fe104c377ca7f0dde10fa382c6591d2d1c0e4bc893688a311441ee464792f2191a380c7b11055079e53d81e7017a06f237fc38512611bf64cf83968df70cb411e46f991d60b62135c623184215ec13542738c4609ca367ccf11a061b3a1f1c41307c51bde3418dce8deb29f447284d306651bce1f8832d06d62b2c21e46f1814e0b5a377cae904691a463478691031d09ce2bd82728ddb0eac1cb446d8ce61c0c23642ab8fb61f7429e408b81160aaa375c047008a201a374c38506391ace6f283d71bae37643698db7107e18d4162c25b1a3234ba155c2c505551a9e310837284db1064353425b8d8e096a10ec6c708d2342410e8d1d08fa34cc242826d06f21a0c2468dcf0cda379424f8df90d6612621eec6c707b91b9e363826c88df1b1c23746df8d8e0872118c6c70461087e363821e84ef1b1c13b46dd85520a9c47d87bd105d128e74782811d2e128c24c80371d4d015605d8055005d05464cf83a702a217f623d8a748b0f09241e28386890f36dc6e883d7090237e42438e0f091a388c3368e37093e19ec2c384988b67347420384170b650d2e18f834b0bf91b6e1d583948c3f29ec30f8aad0b9d1b6665d867d19791b4e6eb88451bb11b3e68d8ce508151b364cf83a512591b2e4b38b4312d11b2639b874515151a9624e83f285e729f445f86a48133375c04c8dd883cb29dc0f282f28547025418482a28d8f34f43398d3a815302a46548cb08d8316bc3d286bf925a1aee5a1892e89ff284c37186e1097a13fc0d146b985b60bb416f8a888d6f24c459889348a27144c28a818e82db05b40b48a888993132410246b591f60b62359ce0f1d4e388c74b8e370cf6196231dc3050c751ac664983fd14ea331466385bd194e0fca357ca7b0166072c1a5ca7b06960c7a31dc2370c751ab620d86a78262068a22bce331c6a104470b84568d4b1e8c1bd463b85c20b62297c79b0a5d05e6059860882e705cc0bc831688db29ec1dd8ab3038511a623684691a1e34446838acd19f5135e079843e821714fc085853c893b308431181de893706ac5458a091261118e26b8a788523118c14842c7858e0a4213cc2c70935096e12d8278845f08bc66440a98152332a148c63b09390a0631d8e88839f0a040e782911b811a8e1408dbc8d070a046dd42c19c920b0233bc0c10ced19ce3aa8a788bbf026c3394225848e061c210822484d3239434142458faa091202dc05b04d20ab226ac4d514f1167e39e85de8aef0c142cf44c18a121d6c2bb8568895b1a4426584ac847b08fc26040a380aa028a113c23d0676089a32fc65f14f513ce19e84f2884f1a3c2d185e9084d1a860cc82348d3f182c38c81bc810307fc536808087fb0fec1fe469d8ee21d840e04697817a0b5a34ac0eb03451a4e53f80f304b91a0e26986828d1b11dc403468b81e6083a341c7a514262232340c5a304dd19fe1d283948cf7391c160467980ae00ba33bc0c3030d19ce25e85ad126119c62d384268cdf25e43d9896a866b0cd419b8186863b29e418e826e8cdb118c24d40a38146036a335c26b04fa009c2de8ca68c7b38cc1b9c63d1c860dca334c69b0d32063a22dcdd715c2376215dc45b0575150e34484e90a850c76592831c8ccf33ec20b8d031a31186653a847b0c31199606084aa8cc70fe42c3c63b0b0d198675383f8808301040b581428ba30e8c2e844079a3e101c67d8d028cbf070c55681bc844b0894109465d830e02ac01746359a1e18d4688418394ea072c09d417f82fe060c544465b812210a232cc63b1d0d195e56882868cab1cec1374653870a24b2328c2a915aa0a9a327ca7d05162a8c142464d8ec21b42325c0950551192639e84d30a79190e53a83ab0c85191e4988b15126d191646c84bd00060afc0d04643808a04e2320c7b9086d186e53b815f154205822fec7710db117ee1c2813c86a31cec3a0813a81bb03740a683508bbb10146f04157901203bc0ab81a28b1329ec05985dc8b0729fc0c682ee89eb23ac16c411f8ae6047a029c13900a604ea113c22709750dae53f83f106d510be28a85eb092213d21bdca7d06f610ba1bac3751d32128c30d858285930dd42fd85fd1bce37e46f0858884070b246548a7714ea324c2de82031962331224cc3750b05118e2fd8498857717f42fd82ba87970dd41e543738bf60dca1fdc2c908c50f760e783fa84f3073c13c42078592)))) (q (q (ReplayFast.packedGroup 6 0x1b6a130c27104c11b762fd826e8c5b1d6431642658afe09940b386dc8f230b04355458191ea13ac3b088bb05f216043c848178cce1cfa40ac8e508e21922408caed04b91d8e53c868f0e7a1d8a0edc1cb03b5203e0ef83f2901b373c405cde50e81200617087248c3b187453d47fd881a10fa3fdc7950e8e1b4c229863508a11df653c8ce5082e1df23f5cdaf0b711f9e3a28e228e930dcc22a83508e7328bc3dd86ca8d13389471b45b9880210143ca450d8a1a16e2283c30505a511be3eb85070d11073e23781ce8dbf1b7c0e7447d88de11f2185c6df08f909c6185827089131ce424447458e7238423a0c7391c1d08be1178744815302a43a246e79a6a1b9a354ccc70e810d1e35483468dbb08343a446518ca21b7226bc4d714fd10de4848436883f214c20f46f38de629fa1f1c3e314fd1e9e1d5899f0f4a0d9a0a8c3a502a1177e04f85de8337182c0cd43378f4e29ea08ac337022919c6485867086ff131c1bf406d80da29f2236c60b08d905ce28b8172885f1f5c21746298c5229da03ac6991216171c03a4105870a04121a8c3510c411e1e7058e251c6e11643c347e58b8e19323c6c68308161e323eec8e50c9211c4348464d89d6193202fc05f14f11f4e3b082308dab3b6c36a47d19a4a1cfa3e4cd19089d1b567128e370cf60b1c38386aa84b70be425e87c90345081e103825a8d0f171c34386d48f9f0fc412e41b589c206d22b7c11f0ade048a3e6c48d1c4619b471b87cb8cf61aae7478e7f006e1aaa2c2c49f0b090cd619a872a8f130be41344431918610c2013c0270805079e0f38a7a879719ec3c441d787f20f2c0eb41e7831a079a3e4c7b30f4610d22c9c7390b2619ea2dfc5bf05811c5609f8a9d0279080e10187408e1b1c5438646b18d621d023a3cde30e8d1e9e28487610f4d1e0e6db87ae893b105c68c418994ee32a42de818888cb01b4571826887db0bfc54443ad992618fc05484650e8a33cc2348d071a3a11bc23e80a70166127469286b10e821e0a0eac3ad07da07520edc1eb0389075617681d503b51f1e27284ac8f8b1e7c41888068f8712fc28881a28abb0c142ae82d28b8710143bc434b869619cc21d42b39b9638dc6f0867b0b8505061598141070a24ba3e0ca7b0cbe070405782088cd730346498a75184215ec335405194fe1c1c25b819300a11bc653f818d0ddd18b605c809d014218b22e1c2c709461d1c2e1837282d30c24378413b82d204ea3b2c2811d2d0d262ca88f1069119c634386708d8f375c6ec86d30d8d1a563b2853c8a8314f434a85408f7f1274139803318191e3e6498a7514ee32a42de878e841729ec055820a8bbb17743a347b594f602cc10547af9b961e52161c6df08fa1de215ece2b1c5a0af41618a888e3b370c202871c855b036415647ad884a09da3d5cd330dcd1e9e342873d0865008e027811f00451e5e66287408f2b37843a34183808a060a115c22b09791e4624588268f1f0fcc013417f9c5638b415f82c3057a05fa2dac8e50b691e1e33d8e330f0d10ae2e0897b0b5a1b84215465b884a196a3c6c44f090d1e2e0138cf08f130b1c3c3c37309451e16013840a84430c5c110478399de1de23c0c309017a097a3bfcdb91b951df620584508ef712f44b647799c2e341c2d98d330dce1a0c6818d190906373c6978de504b61ce46db84890e3b372c164425999e233ec3338d030e39088615682a90442096239fcd2f04b511366068c210af61132311c73d0c451cd633b81c487bf0e140a043dd87be0f72355c49f0cb216162c284988b6b0c34355445788ee200a1a8ce0d1c3e115c2da8e328277074c09d41d98e6a1cfc1a88a8b03b205b2338c5c70ce11dde24880968e9310ec21c86730e9104560c88114879f0f3c0c34775831e139c256477385da2a223b7c45308a91da62f282d28ad71bcc53f43db94f2284c1ed447591ea13ac2b5444588ea15d422244fb85d213ea3aac7550ed11db605e8276848329ec05e824086671e9419945b98d3616e23b5c5af06391d6658e87588d5b29e426985450a7a03ac35647698eb2013a3b2c0eb0a811d8e269805f9426017a3afc8eb05a91d76104843e8b7313a426444a991f60c24027441f8f3a12a2036c4d300d90a6e47287a51001075e0eb841f05350afe2dc81a11c560afc7164759813a02843a9404f809e179a3abc09d0bcd1d5604d809f0ea510de3ce87b7086d15be585856e8ea712f44b883b70f6217040d147518b820eda355c55508ee098a19fc8e514f2134c19f84770262165c355879f0e1a053c44647338e66068a0e3c1c714f51d3671582bd1c591d2e070853a8e930e1409f47158a2200a2386c82b15fe20ba0e3c1c703ba070a344c49103ed0dfe344837e8d8f20fc0d1431f94f6071c0ee831e8b6b0e0c700429b86160a6c2da445f88be0a6a1f4c3e907da2a22311c4d30a5a1cdc09c421f8e1a188c6068c210af6087a243cded0e2a121a251c715094519ae38686230cd508766f6871504390dd638a8374859337b438a82c88c2f1c34311861689331c5424c44559bda1152103c6230e1a081a244cded09110de66f6837884cf188c133444d8c461c3422643d58c461c341ea42af9bda1c3431186c7055d0fde31183f687bf188c38683de84fb188c386827c83bf188c0ef40278e1a009a1cdc70d0c460e6a233c70d08cd) (ReplayFast.packedGroup 6 0x17ec18e40b586a218343dd872f059d017e2db8a7914ee0efc53a8ca9078a02d43b88589181a09cc3c78d2714ea16f4649863f19621e5c67d80a919ea341c2d987ab0d9e1cfc351800b08d2073c6e18dcf09021dc42698a131c7e3abc53d84d508ca36e41eb848914fe3b6c132884704e224341a181bd0b3e18b4104805f043e069c167426586a2215c39c87bb02320b3c306872e816b16dc53a8a770b7a324c31f8ca919621e5c53f8edb14260efc01b8d2719f6324c31f80a919ea341c2d987ab078a3a3c7578a7514f633946778d030cce1cfc35180b50df608ec1388e7f059102d66e18dcf14f6349c6d78db70d66099412081eb016a06542824265897e114c70b8857145e1ce447a851102321834160421f9a4e29d42de8c930c7e32c43cb8cfb015233d468385b30f561b3c39f86a3001611a40e78dc31b9e12042328db907ae122420b8e3f14f60d441d58781043e1b4c13243cb9b5e10146db8de509121c72164c2cb0f4a101437a8b3d05910d4670b8daf06a216e43f38492843f18fc658879719f602a467a8d070b66002c2348d270f56073c6e184850d9e1cfc3518dcf1bca122470b8e3f14f633942328db91b961e543a28e23092a129c1a8867b02f20b1c10f874909450d466d785b908aa1d141a88e23094e0f2a0c1c18314e90b266e18cfb192618fc0548cf51a0e16cc00584691a4e1eac0e7848514f2339467786670e7e1a8c6e78de50912105c71f8e1714f60b242c08dcb0f0214546dc45b7829e29fa2c0cdc319f636bc2e1423b94f608ec3da40b594f6065c05a81bc8a9b066426a44559b8610143b744539a4e29e420b8cfb192618fc0548ce519e6341c68e87ab0d06002c23581cf1ba212042448e3f1b8610146e587950e8a388c24a84a70cf60b1c71f8d2714ea3abc25186ab06e60e9c1968351072a11541288453057e1456335846489f708fc27d430385be0c0c16b450589561db2238c8e508e20d9a264ccef0ccd12de18480a705ad12b6127832f0729119667d877c886f08fc36d433f8412029215fc24f0fb909a6305843e841f210c53c40d783321caa06aca7901aa035a102c7d9072905fe53a82bf02fe16da0a7ca771d5e083c53b814f0409083e1df83c5121a0cb41c88345068626bc53c8a13041e29e41c88345068614742c5806c841f083c19f884a841f0d141a187ad080a370c649863f015233946798a750b7a303413983fd0f2e33bc6848407001611a453c86670dce073c242890d082e33ec2328e2b00da0cb45098e7f068a0d0c71f866b067e102c53d8d27089e114433b86a31b720b2c1eb8dcb1b5e12243ca84530e8a11542478e0d0cda389471b867b0d563b6a0a7ca7914260f1453a89af029e29e453a83c5135e1abc107824f04a212da107c3950622267c1d388fb0612284c3d287c7041e216428a8436829f239413484c9072a267c1d387a708ee11c42c087470a0a29e426988e50d0a1cf425684230b2e152c2a6814f06411d1e53d85828b03284c3d28859086d13261278251096d10de21b883a841f1e9450985990ec21f1c42c843705821ddc41d420594ea29dc1df88470f4a26bc53c8a13040a29d453b83bf078a26bc264820f14f229d43ec824f04a21b143ee420f8b0229ec059884f10ba083a264ca7514ee0efc4238daf19f6324c31f80a9001629e420b846b19ca33cc6838d1d08fa3abc01b83c5080a3a3c6e185bd1c7e26bc2648a7914ea29dc1df87d9049e094436287dc89930e54188899f074e0c2473f8c2103be0ff43cb8cef10b6349c3bc8eda840b239413482050e72210445f85c1061a068c23b87a710be201a102cce514ea16f46498c0d04e60ff43cb8cef14f2119471588471b5e33ec31f80a90016105c2358cf31a0e347423e8eaf077e00dc1e284051d1e370c71f89af040a0f142028dc314ea211c6d78cfb192618fc054800b14f2105c2358ce519e6341c68e847d090a16f4606827307fa1e5c67786670dce1a0c6e78de50912385c2468eaf077e38fc3ec824f04a21b1453d8d2704121cfc65482411b6e087c6e5874708aa1d141a88e2306e638dc33d82c709463b6a102c395074e39fc4358a7909a6239450986850ec61cf4426831d08761f5430684c90d8618e4102486b9a4e1de476d485f8fb20e5242ec29905a5160639c85c1145e1eec2c080a704ed216e3d28a130b321a143e38761097e179442cc7d50fae20ea3eeca7b04121ed219fc8e5048a29e4284873d0a6a1f7432484dd0a3e1f8c19f456589ca159242ac417089d0a8e3de87bb0545192e184864a8d8b23944d7823f10991326342826911ca1f54306863909920d1c362814f0d952146127865b0955213e2c481bf02a6036a160c30d0582136a426c68514261e94269873d09aa0c7431885b5061a246c403862d08ee09b2160c48b0625076e71982c0814b02940ed484b94f619dc1d84849932e25d449b4847847e1c2a422c6a31b9d164e6f285929087134c39e8130879f03cc1e7479184f21e42218c4cf0861210626788c311191f2e33687ca907b0de43a087cc8c97104c325483b831e13142d3892e9073066412e48358d0a15fc221482986a20f2a40fc4d30e7a0c72374c4030939035e06b84d30e7a1ba409c481d83220bea3cec19305f519063ce86408f0f1a142bf86bc8eb319ec163878684e308fc06080c301e6)) (q (ReplayFast.packedGroup 6 0x20fc6eb477d86e60e0c719477994fe204411a411b8b96046c3684777946210342e383b68eeb28c420686ca8ed729d427b83e08ed30efc19c83988eb31424296474d8ada29d23a4c23f0dd91d1e26385448d1f1a3c404472f94ea040c0b3859e83ef1f5c0fb471d8a12133c47285730e2b11ec3a185468b4b044c0838452877719cc39e83ba845f08bc65d80a90c7e324c6488ac519790bde53e82b911b504ce53e88e705ed03be0778132867b169453c427d84fa0cf202cc05914ed081e05c82068deb1f64169417b921205ea10cc239043114363ce8a7e8863207453f43ed886229f21f2c7fd14fd0ab642b850c82eb23ac1f2402187da0ab200ec23f1001005e00e801702e9007e010801f02e909d6049842904ea0aa2374ce230f2a1b4a2d0c5a10d6d0f1e51883c68da739fc36946db897a24ca369ce17094e18843c846cf8fb21902366c9af104d1b16255858a8d830cb429842dd85c60b740b646bb8fe60c343f8810a8d1b1a3453c46b38cca030406186770842084a357ca750b461862356ca7d05ca01ec141469f8a6a068a347caf910091a362668418830729d41d581828d170e9419683948d031a2c0c346678b2a1a1425746579d4e3a5c32c867b0c8f0e0c71b45338a6629e2108ca7d04220a22320c99f072918ce0cc872a8c0f28c421f42a78f7a1eec15345ef83fe181c137413f870a16bc09f41c18ec2183a0a2c10d028a068a026ca7b01560702025c04d00960aa22e4ca7d0cae0a121c8c3fb14ee32a465883908b8733bc68485b2838329ec0e581c08b6f29e43a7876a893b142c169433d84e60fec658879719e20e6c24e8a7886770cf419d851c827704ec53a45ab9d4e130e1fc84c2895b0e9c25645a991ca21022ccc3bf06720e621d0c3b907420e5a11dcea70d0608ec74b4133925e24dc099826281f3370c35180f8880f20dc346417794ea29dc649863f015216f46548cb10f2e33d453c8ce519de342420387ab0dce34941a386670f1e05dc0ef800d001e00e42cc8c208b4b0f5442a459f8e2a29d22ccc187095601522c9c4ab0a91162619283bf073111566d784548987118422f826082f71edc2614175997632f453b817b02e915de28e82e505a915b61248a790ada145c319456d8bae14b229dc8e508f614ea2b3c5a90f0d15863d18646871b0d141c6453f8a3a0b52299c4cb07b514560ee85608a1f13443c3448792121902231ca1308c507260e481c488df16a441a446589a60f6a02cc1170c5201640af4463933a1b02229c56d1622159a0d0c8e508f60d9a0bac1750341113e35d86cc889b1a3c340443b859e1dd21c8c391083718143cb43d79d5e0fe21d6c5ab12f624ca115c97512ee08aa10cc3ab04310e461fe85c90d5107e63b081f8871b0f141c9430f861e14ca16dc30505b50d4641b8576868f339467786e914f10b7e40f8a788593346437342bf92e22c744b64299945e1f92132c683101908ee32c8dcf0b2503e66e780f8840f026c2d687868117022c259414f88ee15d429f40f99c2e0f2a07ac50f1029037639c85c7059d013e3b0804e81ab0b7c17f82d680bf29fc0a78a77078a0efc74789af00be29d42de8cfb192618fc054800b14f2339420b868519e611ac6838d1d1db603541d3899f07560e3473f8daf1d5e00dc3d28a1308fa166406e8a79077e3abc6d78ce5078a3a3c53a85bd135e0c44184831111f638fc3d28a130b32105c67d8c930c7e02a46798d071a3a002c235847d080a00dc73f86851b8630843b084bf03be0b041fe88590f2e215c07a80f919de385c1d685ef0cce162c01a878f0dce38043c640dd981a1cf426988e50ec611c442682731c7e106c23187a701ba0b3c1fe84770b2e385c3cb84bd006a1ec46778581086a199c692886d0dce1db47008683184232a4243857b040d03564d7805f14f21a1453b83bf14fe053c509823b14f2284c132839106860d1428e80d505a909961df8a79072a0814362423b8e7a134c472820f0c62099448683910c5a08ec356814d0a2e1da2132ca79072a0814362423b94f21a143b1873d09a6239431c843b068e0c720e3c8470c120d0c1a2851c81b733bc2c0405f94ee0efc53a8a770b7a324c53f87bf07fa1e5c6728cef14f2105c67d863f015233d468385b3001611a469387ab039e3a3c02f8eaf078a053c76d81c71cfe00dc3388e3f04ca38fc1e28ce519de29e420b8a7b1a4e08ec10f85890f6a02cc2c0831102a6065c427829901b61a2a132c26514f2284c01b83c51d5e29d42de8c930f7e0ff43cb8e8f14f609c416442658b0211bc1674257967a1bd20e3cedb1a4e29d453b85bd192629fc3df83fd0f2e33ec31f80a919ea341c2d987ab14f2339467786670e7e1a8c0058469039e0f146e18dcf09020f0c1dc8eaf1a0629ec19683a70bb638fc37d84ad04a2087c6d78209080a1acc6db81c704820dac12e84891b9619ac70083e90f2a11943a08e0b0e9a1154712848f1c6e1d6210fc251057d069e6f284888243113407dc451082e29e205aca7b0166169202fca7514ee16f4649863f195232c43cb8cfb015233d468385b3001611a469387ab039e0f146e183bf1d5e29ec2db8e3f14f2105c509805f0c1603ec0908a7f1db61ed4120866b089a134c367844f08a21a8c6dc8dcf07ae120424480b5075608fc138869f07760b540a5867304ae) (q (ReplayFast.packedGroup 6 0x1ce53a807300e22674239876a8c2b08fc30a464586860c3a2d5c6590b55163e25e84c50eed10b60cc842c8273170c3d5405380a604e432286fe8a6f14dc2c78a768d33066412e453794fe0d0c1a28676890723943d284dd029e14dc0d144818902120c22d8dce868f1a6461081df0d620d1c3c746af99ca170a34cc203068e1e3c1398c0d0c6e029c13b466f91f6181a335c3c50fb90fce13983f28ae313ac47a8570840f1cf42698a13040d13260078015099119a61e385e088af1b841da84568c6f093c12884c8843b18dc10e45d5861a115e22b85d48c9b1e844bc862281e3101c41b847701e1187653d8d270f961cfa303c4ab0621132610487d1096a13222fdccb10f2d15962898565031d17e63d586e70f9634921a3ca7919ca0d1c39f8719031a34922e4c9af0725171e2fd8a7914260b7a09bc18d0c39049e0938137076d16ce48685828b2724242fc41d385ae0c0c3b9417f94ea0af40e9817e8afb29fc25a82ee864f29fc2068327076515be6838d1c89cf370c20287ae87bb01c453c873d0d22131c2d6826e872303cc292437181e6163a1b7c08f06dd08e66d786830471025e53f80970376145c06180c1017a03cc3d88371009d0dee269854686e3139c3428a78817f02fc53b4097812e29fc1a283430ced0dbe04d875686d328c43e1435b9c06385c6d784051b6e37946e587410dd10bce71186d284c7047c06e425984921c6a11cce7f1b8610146e7848504c508ae1e282390dd906e648689af06d225c20d6c90d0b960dc44b54185897a0afa0b0c1850afa08aa0adc36f14fd025e53b858f0166025a07bc74314f21a442d784c704dd02fe08b8161025203da04bc517017a303413983fb0152002c1c88cf508d23abc6e180011c2e031473f81bb14fe3b6c1f2825d05de3a3c0cc8cfb087e00dc6838a310b66025c05e81bb14fe10fc51883e504ba066428b87610466211c11f89af0c821d543ba890914ea1d0c3b08a790b6e1a142d784c706b613143b586c3017d025e6d7840508fa121404b866b04b21b9c3418dcf1c7e1e741e540978ec201d44ce842f02b613140c7860d0eaa1e6c34788130a6e1c0c04b415b94f2131c2db415985de29fa0a1c48b0285046e04e848b012e209a072c19904b9037639e881480470564347400181ba28bc05e8761023600042e481bb0a2e008c334890b0b8e19ba06ec51703761724000811b017a037407280c1037220042c98a7681cb1d842b7883905e5037605e85170fe60dec0dd85c9023629f421f860702b606e4357849101ca03720adc5cb035a193208dc517037617241bd87bd07ba02f40dc87f3092e29dc3b084eb02360efc0ad45698f421a3a24ac75914e90f762e48a770b1e03143d9890b121202f428b87f30922063c000837b037617243de86990ec213ac36b847502221b1c6e18c2103be0e4467d8ca9045e33d468385b3001611a453b8eaf1db615ec1568e031c7e02cc606856904ba29e467282590e32066420b84c70dce1a8c2db81cf0906373c53a8c9306f2379421b85bd0e8236bc1ee84951b6e16e470547b38f721a640dd85c90f7a0dec0dc8517017a19342e586690f660afc35787f28f7325e433440e781ce20ba334c001017a1f4a1dec3bd0cd10f4e12483d28d3306ec2e48a7f082610fa334c2490725153639e82fc86f71a1453c402389d629f43f9802309221e8c45f82cf10720dea125c76109d6092a273c54d04b9000640e81b90a2e02f43f9849709221ee434c8669000219dc31485c109cd1ee62758761145e092a273c97b09ce28bc26287b9031d207e53a847b083920762e481bb05de29fa2e9c7610ba519d60b7867514e9133e3d081a2836b133c0da46af892e26bc0ad4623926e2c5c49942eb85d629f22e4c0c3018203cc53f43af933e147a131cde5107908861828220818b031419783310ced06ce53e83170b91031605986af01821f640dd851703660974384819914f229f439e80c511ca148c29a84ab14f21cf4269873714ea239407e83af0c46267c342820f04c520562668544902326bc1cc480d899a068a402ca7509ee26742d786188f9f1f3c53f4801892e18a23dcc7b912d51ff6263853c8563085c158471b860a13d2357c71b14fa06ec384436d94ea17a43574355885e11ec3a1852306aa053c263836d031d1d6623d83e0836b15cc46181b4889b113453c471b8166176c53a875914f11a6e3dd8a2b135625c2273c4e70ec228bc34d824a8ad332a453b8c0d0af61c6a299ca790e7614ca03eca7d07e201f2078cb311005025e04b856901e2068a3c6cdcb0f2a1e346ec45ab9d2e12842d547fb91f60b5a3f9c8f503f11f9e53a86eb1012267c09c436f881a0dba062c0b3018a14b229dc52d0e9e134c587853a889f268422747e5897e144401487328fbb091c1c947cb831a132653c8ce509911f1e49b899f072d1efe4cf89af073103a607483988f7b28c421f479d94f2339438cccfb082e1c623c4c2cf0f110cfe53f820906d5028e19f825101451e463ec83c08caf267c2cc4631800a12ca041c08314fd16261d385888a0f0ee41e18a8885fb29e42668630828720dc18941338492141a041c339049e094410483e4810304cc040808305f9040e0b381030285191e12483d2892b39fc71284950c8e1f2a24cce0b1c4a1254336849f0cae12623c6c7950ff6) (ReplayFast.packedGroup 6 0x1e2a1b2c10106c90f6e1ed83468dd3105c16446db9462163a360c2490d81083e3b1820f0f111a2e12486a28c2f083c2da402b88f62ad405386f9005514be263860c86af09241ab433594fe0fc419a44999026208c374437b9b6e0dea21dc57b07491076248843a84a71e2c01340e3884e1bdc4058db706f2094a06fc0e301be10721bdc44d0c2d0cc629f833107290d2e472837a84a7372c3ca803e842f145c31c834b0a5d00fe53e8e03093100be01f802e80e729d423d873d0b5e085c4ce8073100a1074262879b01c61b6a10bc68b04a6085a24ac49514e91c0e39e8ce505fa33bc04c88170f051bfe4868632856b0ce415a44958b5e1252378c64109fd19ae1c6866a8bb70cb42ed40e181c2037c1bd46e99bb2370c13246e7921a1c2a36fca7f081a0ce421e46d38b5a1ada141c2430e15085e53e821707e20a0a368c5371a491b2603582d88d8f30342bd826689e30ce43bd42a78f620a9c27885e68b57388c2478e370cda19ec2d5464f8516193c14281ff11d61cf429e46c394ea0e9c39746b18e7a1d1a1f5c3ff07d61102354c3d519ce170a351c3c507250e36124838c86f71cf41bd468387e21caa2a6c54d14f116e625583c080f7145c16a402b80f600aa147c28f0515141e11f82e90a7d0bce7018e17080216e428382f28b530cb42d4466583321de232ac60d0bc9048e28481228c530eac3584621834e116c24346179016141c22dc45b1b950aa620982a88bfb29fc20986f0873b0cb41ce449594ea267424a45b789560f022d4c4ab0bb509ce13986a919520fca0deca7b017a07ac0de459b8b3629e22d0c7851952203a2cdc4170589163e0cc82348afb30842bd83f68a631e5c30281de84430b9447585e282d71e1430283fa82cf05ac0b3822081b729e4672841701b505c653b81710c3513a627484c4838314c4127825104921f640e0895912ae254c48683e50afa29e43058b090e1915be21e8a79033216bc32a4531921a152453b41c18a6224342c78531121a0e4c4ad895714f20704486856e8b1f29ec04183928adf09441278a7f096a0562298c3bf14ed0fd653c84d3142616da12bcd030591077e0ef86a91952203a036ca7d0f4a284c12b806c8273119c09c41058806101c23483d507e9006e00d8105027901fe03f858e88af1b8c22b426787ce099a283cde70e8112266f38744890f379c24444819bca1d12232c6a3090111363518dd0884f1a0c240440b9a0e347a117c22f19e5002e117800a815302a46794407815233d2201c0a900150ff630b840287f7185c20543a58c2e33c2139c27307f90cf613983fa83bf077c1fe42a3933a101a08dc413054503de04d811a80e301c407b427d84fa0cf218cc46514f1002618c800886670e9419941e583ca29f2009c1970025107e48585a087bb02141ee42ef85de29fa09bc13714f505ee3ea817a882b214c24344078b5e12f43d28a13127104e6234813887eb1eac36f413982721b7a1f3c1df07f50f5667d84170add0ae61f382b881f70f5407d43c98b2a001a1a0c3411516269c41743a381be1d2a1bbc9af02990d5e298874c83f7162c28c8058801307ec2048008869723ac16b4333933e0e9c2fe83668573141c2e88398848b166c3f342298612189a0fac3c3001105a6172816881d3141c07441ef865a10da0b0c161035507965098332835f385c310419f9426164a0a6c3a70731042e3ae8a7e81cf242420f814d04890366073882480f711ec08540678d0a1d8425f4015859e16a2008c73d09a61c9a007c015001e004453f80f30af9004e00980110e69016612784ab0a3a01ec034404391ca101a010c7d9049208fc18683130d861b9c114832500b20044010804314f6199416089611356269c59b87bf082a155453a80df0b3a068c5978a79086a019c1e4887510ee0d2a021c02100b206a411487d904920c3436386c30626122c1608491034626ac4d38b370f3e10d406c81a311a2233411f87d90b3a1b24434887510ee0914226818e804329f411483250042182c384402180b2004453e8229064a1f64124830d0dce29dc1df86c30626125c010819f03e9008653d866503ca122c16081a312c22cdc4088415073e0e8c53a802103fe01ec0218a79037a11ec3a7877106ee1b42010c1af14ee29f40f782b9086a1ea414183f505ae0a4c146828f060e00840b881dd02b907d63ec8249061a0c4c0fa848b034507d602c8229064a1f64124823f061a1b1c04e84db12c21efc20a8a750d1e06a43c9818f084e29e20d7c8eb02a1067e18682490fb2124418940d9882a29d202cc7d904920c34189849104520c9403382290da61f6411f83250f7e0c3402c868e80cf182c1f2405984521b4c20a8a7508f608fc3ec824914ee08a419286d30f7e0c3440188eb0aaa1ea440883bf0626125c255811702be019c4b080590c5206bc37380d909ca1e6c0c740d994fa0e8c3b886d1033e07d427980d906ae0a2a369c7d904920b02114c7d904920c3418986c70da608a2373c95f12c620ba114c48b14ee068c114899f0ed229fa36bc7a1086a234c15c8a7c8da71f64124830d0626122c0d186d3061a29dc3ec82490d8e1e84381899f0ed229fa369cb1714f11b1e4ac8953105d1b0e4a68943105d16864bd85a086eb39fc74183748d6308fc1ce465b91f60b62277c0130022196a239c5a709dd))))) (q (q (q (ReplayFast.packedGroup 6 0x1cf42fa802506520b4c16a890d121601cc17f830705c60fac320843d087e12540b680e3021e06640d8847f0ca500fe69281e1061638fc01f890b00e500fe316864d104626746e18c930406121431f840706f23b6c38183d5007e1eac24c401b804e019c245801903461ec418682230ec229f4248873d0d0a1bec11f801b004a07844858072805f009c033848b0032068c3d8830d04461d84248873d0d0a01fc0248063010a01241ff84091462122c0138067097a006418681a30f621b5c3d080050ec229f457f8685092e025c099802f0fb209442a3868f0fca26743978a7507a206b4079815f05ba12cc03c8286805f29f457f802700ce122c24880190346012404b806300fe0ffc2048a3106520b4c2fa82d505fe00bc17184c703e2178c53a83a105ba14540b1408588660784039862d0c9a26ac4ce899b023617c2039c0670d0a242426284c706fe139444a8861095e218c43286e5040209ec17b85f111c2059438a4025804a18b2031c48b004e019c25e8019061a068c3d886d70f421d8453e8aff07e20cb42c380dd105e08141ae833311d60a2a024c02700ce122c248807f146212f400c830d03461ec436b876114fa33ec20b8ca9001611ac57f873d0d0a0e0c37d82e1047e03ec61083e7196214c420383d50036078471f82d9053a385c01781a9010a131c1bf81f1044221842f883cd10cd00be2628655004b19344cf851a80372bfc04b82ca80331d8453e80270922122c03384bd1d5e33ec20b8ca9001611ac57f873d0d0a0e0c70184970e5614441c485ad085619d470b8edb146213b42af84e519760e2c61084c507ce1adc0318cb10b1e0d0c1a28531080e0f542fc81cf003229f401386850ec21444518873d0716122c248838909ca13140318345068616b403384bd0d6e163c0cc854b085619d40e68aff092e08fc01781e10596141c024854501e607fc01281b300e6066c30183ab033a042400d40199b5e109c1bc848d0202025c0db819704120c542558019054e0afa080cd2503c204044ce8125075904066d78a7d19260d1c6db844d05e60d6c09081011b8504963cd84f682030b9428e824905b500be04b8209065200ba07dc01d14f9038e194858b06a9037657f84911356269c40c83770e5e1efc40881550f260db40a881d1031e23a4272866680e31a943c540638d0a10f40cc854d09aa147c0d187bf0c59009e34280268063225470b4027995212440b38dc30dfe00dc73f8413080a380c7478e3f004e243448485b3098a18cc76d843f1d5e34940388ce50a3229d41018347045e1c2c2e181391b5e17e407140279952122c57f84910af6059c39e86ff14fa1d8401885bd026a06340c885191a4a10cc0f08ce51d5e08bc013812501b9009e610810107ce12f465887970b8617e40a28e03080a370c672822f0b7a0f9c6588797027212141bc8cef1c7e00dc73f8a7d07063a3c50786331db60d0c2bb8c0d07ee009c2cd88451016123c01f866d0f2a1aac6e5867b1b6e36e471b8daf01f6388c6498e17133a1a6c31187bb05c208fc3fc87df0d6a018a0a2c3af0a3e1adc28d8395133616b42d382c10686051425e851f0d6e26743f085ad0b4e0b042f889ab023505163f1860d0aee1ff209ac0311952122c57f849102ce1bfc2098a7d0706380c3b0873d0b1e0374610813519ca16f41f38cb10f2e33bc11785c3001611a471f857b1b86101439e8503012e0b2c606871b1b5e0fdc4ce847d004e3abc64984850dd209f41bc837b1b6e123c6e587951c161b5209ac43303c2040425e851f0d6e2674598899b0b5a169c18681a30be21ec421a85f704f608045238a4102fa060434d82f6824b1eb41a186328203133408081e8823709ec5238a4081bb122c248873d023615440b480dd0e361ac425e8b310d6e177c2d3830d0346063c30682230be61b5c44a864a806338fc654848b15fe15ec0b38dc30dfe00dc73f8413080a380c74787610e7a29d46488031133a16bc75788eb0c9a18d409284130e7a063404b858f05ae147c1848364824b349409286330b1e3b6c00783430a32339429f84b109ea08bc6068c2107e609cc38685c302720ff42fc8485058a21141bc880b007e1e546e58db901f60adc25441258c9a051449a40df804e166a018c48b0e7a125c53a80df08f62674018864d0cd6049419183ad026a051c0f484c71009059e39e86ff082629f43b0849710420f141248259005a037c0b383930dfa243432685d90c8a148c27885e68dff104c53e838a8db7068c3e186db0bbd0da628f864d06d2163a06fc73d14ea11ec4ce85af103e037c33a866b0f4225e432686ff125919ae39e880d0e4d0b36672878484ab3abc34588470471088676d8eaf14fa380c4ce85af04421934166828b121a254412e866b105e17e410281cf04aa08e2397c8190f7e1a3a322c2490d160e343224115822a12ac2ed430f84920e34397830e8e5728bc28844f181361eec411872b013e1704278472f86861a8a395c3c504920e4a38dc64d0b2e133428f42638142098a2c2ccfb082e32a4005846b1926080c31f840707aa11f42428379091a19b42c286590cf638dc71184990592340c6728cee82c7125c2e581628a8f26bc1e2882e81b31bf43a485d480c70eac28d86e701b220bc3fa87f70fde188c25e8063099a151a38cc09b013e147a386c3a50c0a) (ReplayFast.packedGroup 6 0x7453e84d30612097c05d80b701e61c9447586950056012c53f86fb0019012e2d78a130d7a0e544d084fe8057211c53a400d8a12105c025833714fe38fc606833d080634942968a7d1c0632a465880dd080e018404a8a7f04ee02ec05b80f3061211ec27a873d0e52131c2968a7d066a0e2c518839513420e9c006802b0102144204ac30f01090206387812e80c3303419e8ca919620374203852d1c0629f420b8e3f0806349412480850a5a29f41c18e171c0609246e184051a4a36bc606833d080632a465880dd080e11a4185848506f2123453f8e3f06d6032431b8eaf1b6e0dec6e58e230f2a38dc33d8150809714246928daf181a0cf42018c9304e6101c234830b14ea3a3c53f8edb1c7e3abc06d8eaf061229fc692824904a2093c02582491b8636bc606833d0806324c139840708d20c2c20284850fb229d40058e3f0e7a05bc1ea8ce50f5633bc37b8817034e36dc09a8dcb0f2a051433d82c70196134c4728695021e081c17e891d0b69012e73f8177012a003c2098519084a061c428823505ae09d4025806b00c2020206dc2770bb602ec05b8e7f01e600dc3458dc3080a121406d811502b1036e01b8d251b5e303419e8403192609cc203846906163a3c76d8e3f01b505de01b84171a4a36bc606833d0806324c139840708d20c2c53a85bd1d1e3b6c71f85810f160fcc6544085806e39fc6d78e8f1c2e370c202808482df0c2453f870702de146424e416f94fe104c18481f303ea025453a832d0e5a0e9c2b58707087a29f428c81990d92134c39b87250dba01840b6410f94fe0cb41bb82fd021e19a43a94167828a1154414416599ca0ff20b1cce501bd038e1bd837901c5027e284809f04c5051670b814482ab0d641a6843c814b324c606827319ca33ba038ca750b7a324c2fc82c9014a01c46814151858e032a0a6cc93181a0fcc53a85bd0599051e2a78388828b129c0988e22826b385c249848d1c460e0c700837a8263120422d8488824b119407d83790b55046e29a817506dd04561a380c901f1043e1868701034502e6184869681371cec04d80b908dd03ee6e1884501f504266dc8dcb0bb9040e31380ad0c0d04061a9834f0d5903ee202880a81cb0efc192814c81c739fc70b83830f9903861a386c302fe36dc159403b838e00ea06ec41b04e503661c986fd070e243432640d7882e33ec3c58d030f9233943c240d39b5e1fac200848881a3065c1c840cb9db629f40d783730502128c08e83748193101c35785f8807729d42d7873b047e125c01d86fb05d2284c34280750916124416a80ad01e619040cf84ff031e132c35e40898c5a15fc3b0868500ce12bc0c284e50111031e1b1805e811b243434c408587063abc76d821c80ff0efc03cc3390c5101ce0cc86bf0bc204342674063921a0392024c0670d0a1d841b44041933e1da201fc09b0172159a00dc23f0a7d006600c84d300161cf419c82b511ca103413487690f22267c22b81e88033002c53e8339081a1cf43b4899f023a10f40cc81c105fa122c28f400b8a12002a006c7d90faa18341ca84f70b46267c1d38618801729fc3b0800b00322394070873d15fe019c00684630f4a081c53a81a3061a1ec411188cd11a200fc00c800b001a23940708067097a00c410381a30f6238fc186825b1c2e118c649863f0406101c1ea822314ea16f401a8e7f19521d847578405082e33ec747873d0fb2206c30680250dce370c1bf84e5121a36bc76d886d040a38043d3801b0a560c441848730807f151c3a480d90baa103c124899f132e266c2e384db02de26ac2bc83c90681003600c88e515fe002c03387610d0a0384269873d0df6161c19680410d0a239407084d30e7a1c54006803e808329d42ed83770fb2136c3f280b9078e09b2006c54b0711002e53f868500322394070800d0082385c654800b08c6324c31f8203080e11a453a873d142600dc3d28e7f1d5e134c74784971db6003c03985031a4a012448683430bbe147401a80630326024c225806919ca09bc0bb8e0101a6034409c83850ab6190c71f82388093140c692873d09a6211c6d78ce50616170c3d5804880e7006447280e1001a0104654800b08c6324c31f8203080e11a453a85bd0e7a284c01b87a51cfe15ec20984d31d1e303439b84230c9213741f98551097a1e2c610871307361ba40e78049121a177c42484d9075e1aec08f899b0fc61b7400287b10446234436b8579096626ac046865080c703cc25584b880933b6c75788470d1605646d783db084e38fc07c404181ce1d8c20e400d89a61cf419686fb01ae1a14098803f14ea04542ed84ad001a014201fc8e508f61c74393859d0f3e0ccc1024031921611ca00cc01914fd00be53e80cb018e032428e8625020603f40208316804f0c1412482d28037002c235847d090a0de4246866d181a053c1f983810f16127c68184c3059208ea00cc509004e1a1420b8cfb080a380c74787610e7a00dc248848b00ce32a4005846b1d5e006418681a30f62088c00d8daf00c639fc01f801b00c639fc6d7802f0916009c03384bd00320c340d187b104461e843b08a7d09223abc57f8037080a0e0c7018e8f012e38fc0998dc300921f6412782510d1e0b04104899d0e5e163c48680f30d6e06a42d38edb031e1614018817a8093019c0d187b1061a088c3d08a7d097a)) (q (ReplayFast.packedGroup 6 0x1cec03c87d90faa0c4428488fb03c217a400c856480f3000c0178c9108c61a143b0800500a630841c58a310a2200a467d873b0a120784654880f19ca1e1465e85ff0c021552030c45108aa0184034cdb7099218dc0818577052e084a030ce1709ce05144144059933a131418082a2805f105c67d8daf1db600146928e1700b229f47018383005e38fc2ec805318420f9c201846b06163abc11c87ab07aa3394054402f94fe016453e876100ce1a14002832d074e0e2c2ec8a3105ca14441028811058217943fd8311049e00ba02cc067000629fc2b68463065a0e9c10288110d0a1cec04d830d05821ccc47c84790aaa268c4cc86130692110a021cdb709cd000e53a8a7f00060efc03c8a7f0006010c007850d0b6d012e53f85190e0d010e6d78a7f00060ce4649863f0806349467d841708d60c2c0218dc3080a12140258e7f1c7e0f946728347015236dc1ea84e70f561bdc0d38145026a09e433d8061009629fc00180410f2229fc2068339087a066402c40619d5e032a02cc06703821c642da4053814e08a2025c0030b1229d2021c5d9000900963f487f10c45000e53a8003000a071c53f40038086009453e8e030006324c31f8403000a349420b8e3f05ca12dc61081df080e0212021c5d90009009653f8a75004a071c00240258006284c01b8e7f1d1e324c53f80051a4a1e9471f85d90086104c00c80530fb20c4475788fb061230840ef804b121a177c3b080250245014e0078a7f0826176471f87a5142601840078a7f0bb2146412784ab00b20bbc28e8093010e24341c7806911ca07fc3d28a130bbe0794029830d042a044c083864b055223ec22940538f4a103c18988fb0ff60aa4067805280c30c4447d83090626018448683430bbe14fc2bb830d05ea13442d281e480c3324c61081df006e39fc757804a8087349400285d91c7e000c7478eaf082e33ec2028dc31b5e00dc73f804280a3324c31f8edb14fe0d1c06480f8809710146e18daf192618fc201840708d20c2c2428edb14fe10fc67283470b861eac07c4043992618fc201846b1db6080c20382c319ca33ba001ca7f008629f453a80050d860e9c196838b0de61a1451887610bb20b9403e8811040a000c3f24043808629fc196823c808729d453f80430e0e14642ed404394ea0e9c53f832d0d82081420283771b8600140ea8daf0ec21a1420b86c3192618fc2018edb1a4a385c67d846b061612140258c2103be101c1ea87ab0dee069c71f8eaf07320ee41e1805f02fe1ea42468ce519de205c6db84e7028a19ec16384a306e638cc70f8e0b1c020e2c0218a310fc9012e53a8a7f0d82370c2028d251b5e324c31f8403082e33ec235830b090a0cb4396800503aa1b0c1d38edb1c2e029c1848eaf07320e541dc83c319ca05fc05483d50f561bdc0d3848d1c7e12dc313830303a638040b6813b1016167c0668e2301fa0384428402b851a1a02004c1ab0c45001653f8009000a08fc27c4005981a0cf40028c210d8e03742038d250012339409c85c30f5636bc213809f14fe1b7c0cc83390d0a056c71f8eaf0ed20f041de899f0fb218dc6e188451b6e10140d38dcb026a1e540a2867b058e185c06540099d1e303419e8403000a308436380dd080e11a42bd8a7f1db638fc6928e17082e3abc004823f0df639fc01b805119520fdc38687130f56073c0258a7d1c0618ec1c1812500560b142de8c9102c9014653f86fb006e39fc11f850900161d8426f8eaf1d1e303419e840318421b1c06e840708d215ec71f873d1c2e29d464985bd07561b9c115826b074a1404389862d0f56073c01584d3040e068c25486f90d290026002850900161d8426f8eaf082e303419e840318421b1c06e840708d215ec71f873d1a4a36bc1858009000a14243b086850e7a078420b8c0d18421b1c06e8a7f1c7e349419680510a5a01844ce85e914fa0e542b5838b07e228c4288835506ba23ac14786f880a30cf4201840708d236bc1858a7f0b0e10146e184851d5e15ec6108edb1c2e29d464985bd095a176c13583a504a21c4c02887ab19f6205c67286f70f0a36dc0d3878d08a204d40b34009810214b40308a7d1c0632a404283f7078a096438680d9029e1c4c0d187ab056e109c0044081806e39fc606833d0806308436380dd080e11a46d7830b0a12002c3b084df1d5e3a3c2bd873d14ea324c2de826b074a1c4c3d584270102303419e8403080e11a46d7830b0e261eac2138edb049203e467280de8103002426988e50d2a36bc21380371cfe3abc7478edb040e068c06c83c502c603e2025c5af0a121cf4269844514261e1c2b087a3089e13f2015cedb14fa380c1c181630249003639e84d311ca081c2a040099db629f4701816301c50016006800514fe0ce42068269003a01fc53e8a7509a615ba002c5091a4a303419e8403001a339405484691b5e0c2c2028a7f06721034134873d0dbe066434683bf0012056c1848e3f1c2e00ac36f819914fe0ce420682690e7a047453e84d30a5a1cdc47282df0d2a165c53a8385000a1c441d3808b027900ae73f80410bc21e4418685d50b6a1a3c12c88eb0df229f470187a91b860b5c127851907060fbc242842507aa0de408b87ab091a1bdc336880b1c4638dc33d802b0ade05c42f6402b9a4a324c13987031d5e032a006c68514fe0034284823f0e7a) (q (ReplayFast.packedGroup 6 0x28c610806703be101c1ea847d090a00bc0018503001a0d0c0338761068a19dc06a81cb0d0a0cb448688fb0cde1fec47c88f1089205d431386f5032e01dc00982ed071e29f40f68a130f4a00a442480ef106e266c3758245100e16540ec838501d603b4003849a805f01a43ec86f50742162c29f8eaf060e38041768051195200bc038806f057a08e201fc003001a29fc00d8345068638fc2848685082e006439e803f18423abc53f80a5065a3b6c03040698626050c034802b032e284c3628a7c80d30c34015842b0b1e28c409340618af6370c2028c930c7e100c6068273080e11a46d7871308fa121453a85bd006e39fc7478ce507fa32a4164827d01f100fe33b85050eda02440cb84290fb207fc2a281e90aa60ed4189402b897a1b4c1864029897a147c35b83af166204fc31886da801b000c00680830a910036001803f005200342318a7d001626740598a7f0b061a142d7873b0bea189c3ec8351005601cc12e403f807e08fc28480030d0a00a42d7873b001a01840dd80970d32196c1708a7d09a6111437886bc80c300fc11f85090d0a00a42d7873b001a19041658a7d088a284c26984ff0d7900fe0018a7f0b0633ec20b8c0d067a100c2358edb005216bc39d800d1c2e36bc23d899d007e000c03080830655018600180290b0638fc67d8417181a0cf4201846b1b5e14242968a7d19ca02a41ea847d0706380c76d800d1c2e09541648d0319de03746588ca8807f32441f082730e4238fc00d8eaf080e14b41ea8a7d1c0611f41c18ce519de340c01f8239010613e202cc99f073100a653a8437000629fc00d8dc314ea324c31f84030b0633ec20b846b1db638fc01b85bd001a39fc6d7840500521f6410287910eda0e4c1d083a91d5e3a3c61083c303be101c1ea847d090a014421f83ff1952203c3c58d03059203e43e4814d016603540174029800629fc00d858314ea1d843428019001a00ac12e843f14620ffc204851100520c4c02c81cb016603540e287fb03ba01ac0744059800629fc2c1801b001a0064015815b1d1e36bc6e18c930c7e100c67d841708d63b6c71f80371cfe385c60680a504e6340c203840b059211f421386f71d5e0f2c3e4814d195100d612f82cb0952081c53e402b80361d840338685037606540cb84ab05a618ac22483510bca20943f284bd0b5a0f1c4aa86b6803714dc099400d806a000c00d8a7d0d0a284c00680c50f4a182401580750a661714217860d00b1012e1cf83b90731009e3b087e48037003400180c514fe1f3c0ca81970d89003600185fd0a12000c062800d0096003400180c5004e0b5416988eb11f618ac29a87610d0a29fc1d980191462006a025ca7d040e1d7c16988fb0612013c3d18333072900363ec823f001a093c1288003067d003653e82070a5a134c47287a5084629d40f283770226055c00680e5123a18b201fc417059100ee31c852c806b17f4001402f8a2a0722015c7610006031453f80d50d0a29d40e581d5005629fc2ec8a75074e08140ea872d032a065c33784ab0c0e0e7418389af00be05b40a1859f0fca0d84518843c80571bbc0e2840903ba0ae200dc7c30f620c82008c7b11062088a002cdaf1b861014132400394fe0044001850d086216e2001c00300220ad453f40039b5e1a1420b8cfb0022000c39d80051a4a385c36f819919ca119c235830b003629f47018383023a39fc2d785e1021a026471f85d900a6370c610848507ce0de4054848d07aa19b43d586f71016388c71b867b1d5e032c2738db7102e33bc2988cb11951006e34280030e760c62008c00314fe0014008802f082600ac53e82f1047e003c00d8311068612ec342856f051a07fc108402b800600ac231402f8022000c39d8a7f000a1a143b08075005e29f42ec8609003a08fc28b80b1015a0c440f080f311f600642f5862b0aca24243db80f7011100be001802b00ea1d8434285af00221cec53f80051426182427d823f0a2e02c4056831103c203cc01d88fb0c8217ac2c985648057004453f832d047900460018a7f000a004401784630b5e267453e800f05ca040c0fd80b1015a0b4407986850c661afc2f787a900560a22017ca7f0022104c196804b02aa0e52008cdaf1db600146928e1719f6105c0178c910c7e100c235830b002229f47018383006a3abc01f801114fa0e0c70b8e031a4a36bc20b8cfb005e324431f840308d60c2c01a84051b8612141bc848d000a29fc757832d07161f3c71f80531842077c06486f71016388c71b867b058e032c03484e6807f38fc029823918421eac0ef840707a900d62ec80048023000c3428761005e3244002803503be308447280a70612142423d834b0dea1f140a38010806b00bc001800514fe1d84231832d085e00d43ec87d5072a0c444cf88fb061201e201acd25005e324431f840707aa1eac0308e01000615b47578e3f085e019c6d7841719f6100c235830b1db600d440b8ce519dd00d670b84051b8612141bc8daf0dee202c71184930e7636dc27381451c1619ec70f82c70946267450987a506e601641808e33099600fc01a407980160db42b24061800a000c53f856d08c60cb47578e3f1a4a36bc20b8cfb005e324431f840308d60c2c2028dc3090a3b6c70b838300a60e2c3e78c2103be032437b81a7091a018453f80030d0a1d840028053085e) (ReplayFast.packedGroup 6 0x1dc423a40158f4a284c2d385ad002a068a062ceaf02b600dc74784051b86349c6d78c0d067a00fc6498273080e01e418584850d521eac37b81a714f239fc6728cef102e02ee71f808681730d0c33b40b78a5a29d41248a13078a000c360868b071a1bf406c8a7b121a0d0c2418677077502d62858132816719b470580b1809602be051867a815b096420985350b1e147a055c50b0a12173a04bc30514ee092404b8524814f0c1453c8a77078a092419b80970725029622c877c81470e0c34440998706123a026c7051c3e3a9c31e8099009902864bd8750813715ec6108c0d19de00ac53b40999d06026204bc343068a19dc04b40898cf6123c163849f0111026674780370b9902566068c21010205aa035ca7d00d60a4c04a408b8e8611ec18484f5052a1ca40458366812f0924169403d846e015c061803c812b0b8416c409383160c1416980c3044902461508440811f02a403c408b8f5207fc43f8284810330342be40659d06020c01c807704c200dc045404b9d1e023a023c1091c15011630a88e508ee03c43d387d90c21010e74184a5006e3a8a01fc7a5133a068201cc037010100ce11f822c8033006453d803f14ea072c0258047121a00cc3ec834300861f0401c84b914261e940a981490dfa0502019c047003229ec01f8a7506860d14021820b0072026c022803280870d0c1a28042808f012c00c8a7b007e29d40e5809500ca1f6436785db072602cc05a814b05aa2cec50987a511ce1ffc35f804707bd01962ec8019007e0254019c4050032349c049803f192629d40198c2103be29ec0e58137020a101c1ea87ab1b5e109c6e186f7034e3abc2de8e3f016602d43da821f0a4e1a7416a858b05a633940f6860b068e0f041d084bf05da38041a882bd1b6e3a3c03280050121025653d809514e9010e0218a7a8123123c0484095808a060c32f814b046502466e587951c161a2404a841719f611643b784510b41012e00c803f14ea1ed400c8a7b14fa06540cb8098808702ac0df403f8bb2006453d80430cbe07740f6803f08c60cb4025825d07d202cc06a4043803229ec0cb8195007e118c19684ab070e0e541e1832d14f602cc293872d012d00fe00c8a7b14fa17d453e80a3003229ec1b5803702b63a3c73f865f03d6308405084050126024467d841700f6349c6d7830b1b86121470183791d5e38fc29c80b30f6a0b941288ce51922010c0ef83d519de1eac40b8087007e0a7c22584d6814729f400c8a7b032a065c04c40a1803205e453d409b815e093433c409981661b1204bc39f0ba20bfc35c40938c7e0f9c6488033184101ce0498272809b0f64039404594f6065c0ca828304861bb402283430cba054c026409194f6063430f407380e60242047c705006e023a043c8451b6e04d46e5866d0f2a127c0a28086811301dc31e8088812b19ec31e82910eca023e24f808e81131d9404440938c0a17ea048c07104c100ae0ef86050055023e03b80899d4e0224130408780ee19ec043826081171984038408987f201c2043c66300e102166e184050909020e1408e9881031964250407d9c46124a03dc40308d501e6201846880ef3b6c22e40739db61182038cedb08bd01be47582d6806b0fc4039402f811e00d2016c02d005d01ae1588a7c80c3077c21d405187fa012613983a4808718fc67280a8807f0a7416b40138ec21424009402791ea050c3428a2f004d00ae1338796804b36bc021401980d600942ec8018804b0cb453f401994fe000c030801900d601241a1834506721474005803f121a284c3d285df0f7623d43ec802b104a0c4c4d5883710660c3417c84d109c2079422988e302c2009201fc58b00d9006601f80190492175a01fca7d05ca01ac1a6832f00a20944198401994fa01ac00c803f00160cec2c5403f80c2000c00c8a7d05ca01ec3f940198006018453e806b009200ac00c8a7e805723d43dd8069135629fc3ec83131066050c1278251121a0d1428c80f30a3a086c2768453098200fc2b9802a80d71a2c53f80490032000c3dd80690c5614640ac406991ea0c82033c8f510590186001816900d9014e26681e880a30404210404f8fb21c92024c6850006012414c804f000601243b088f500a2000c47a8a2f0d0a092c03383bf0042162c19d839280a3002c1af404f94fa29fc00c87f301ce144a024c00300a601b201fca09141e0d0201ac0a10a1d00be0af815d0b961dc4307402994ea11e42ab4013891615d42b8400d99f6105c12b40078d0629fa001c00d00060ce453f40038006003453f832d00320d0c1a2890d000e006c33b801308c629f42fa81fb005e189a009c003001a29fc1a283430cee001c2d787610a12004c16582eb0069004e606833d0806000c53f800d068a0cb4003873b00ea00a461086c70a62101c23485090ec215ec00d83430cee38fc2d78edb121a385c6d7899d08c629f47018eaf070632a41fb870d0e2611f411c85f90236004a017c7d911f6019c03440298f0202e4282876d061223ac0cb84ef0fb211ec0ff82170a79004e342804900e60f8a003c00d14fe0d0c1a2890d000629d42848677000e0eac3c0823f0596146c2248a7d0c5a081c02740078006003453f801b1b860d141a186771c7e324c31f840314ea105c1968019006e39fc76d8e8f121a385c6d78405007e140c06a8cfb08d6)))) (q (q (ReplayFast.packedGroup 6 0x1fcc39e87bb0d0a008c338800d0fb2013c30688eb0352131c2a186950a7a11fc02a80f30d2618ac0cc826d0642223c008400d80c629e4010800f013a29dc00584051b8636bc67d8c0d067a105c03d8ca900e6101c1ea847d090a3abc73f802f1c060de4006402380c629e404e802114ee025c007800b0f76008c3ec87d70faa00a453b800b0fe60d141a187ac8053172439c83210232063c45485428047018c2028dc31b5e33ec606833d14f2105c03d809d004229dc6548073080e0f5423e8485001e00543918d250f561bdc0d3800b1d5e39fc0178e030019008653c800f0e7a29dc020809d0f2202341e0824f077e1da43328339087e15341be81c10042175430d802311f601bc21284f3070a04a4014409d801e29e40018a76812f14240074063801e29e428483d300be29e4007800314ed017e51782490d0a1cf43b08a7700160f140fe80d90df2017a030ca7d05f2068c031825c80bf053c3e14051817a04ca011c4d903461e84011400f801e29ec53b83b1018603040798582801f01440078a7914ea0dac29d8a7c80a3003c53a805114f23abc6488c0d14ee39fc6938daf067a09cc203807906160f543d5842714f638fc0de8c210a760184701881706f20dec04c866d1c7e056c04b804b004a382c0574051807e29f2026c0c301820dc2022c0c101e5006e04c80b2801f003c0de8a76801f003c1b5832d074e017c1cc400f94ee29ec00785cf0186030407982ee801f349c6d78c0d067a30842bd802b080e01e41858a79001e01b467285c30f56109c028804d1cfe3abc71f8a7b19f6205c20b8ca91b6e0254226862108a21fac06980990cda006c0258083015d003e2028eaf14f2003c53e809d015602dc022409d94f2031405a80b6809b0ce41f2400f9a4e36bc606833d184215ec015840700f20c2c67285c30f56109c0288e7f1c7e29ec53c8e1702b60e0c00d8e8f1b8600dc37b81a7091a19b424f804d0b9e003c05c8158809b00dc7478e171cfe15ec6108daf19f6205c20b8db7004a0514041867b009900263dd873d013e23d40218069062626bc3ec800901b2068a046c73d0fa614240218568810730347058e0d1c06115401f845119260fea021c831061a047c40a40399d060aec04184a5008600e475481d680c70664388401580c60dac53e88e514f2134c19680150e7a02343ec87d5072a267c1d380c6811b005405d806306d60cb40468707017d023605d80a7011a29e453b80150016018c196868506d629f4269873d013a10640cc825c818f0ccc1b68639055502fe53c8a7d11ca134c3428a2f018e078a04ec30d0b6a1efc2d8408d80c60cb41f2406394f2005403187d70faa1a4405d80bf0e7a03340ac890d011a16b44bd86b70b1e28c41db812b0b7614bc0f4408d817629e453b80a700c62cec3ec8015017e002c0468343068a24343ec87ad0011023604f808c8013027411885090a6a1d6c3b388e90fc223843ed8008811b1eec0d1808d0022036444b86cc819b29dc53c8015014e018c3eb87d50d221f6405d80bf00161eec066854d019e28bc3ec87bb068a0d0c046809d0fa6109413b40cf8c5601a2046c4bd034606e406c406380c605640538a7714f2005405d80bf00c600c44bd85ad121a1adc0cc83e28063002c3dd8031106e019a018c00b013e00c2031ca7914ee005405380bb19523abc05f800b181a0cf4039840700f239fc2028dc31b5e0f5423e8485005e380c1bc800d945e1a1439e800d0bc2018c050400d8d0a01b439e8ce50a9a33bc006800501320c3471f83130cda012c33d80a31c16009440b8d25000205d4078808c819b28bc0f184e90141023651780310bc20234050403183460c6c44d8010805f1cf447280f51426105415680f1031e00c42d3802f097902fe39e8a7706721e440e08599077e1a143328657078210fc32687190d1a093c010837d0fa6068c2ea81750c3605cc21284f3017e0e1401440cb94ee303419e8ca900e6339467740bb94f200540018a76802b02ec53c8a75002a0dac29d8a7c818f097445788a3085902ee00a83a7065a0e643e7805f94fa00fc22380c704b900566938a7b002a29dc0de805f07620304061841309ad017e0538a75007e29f47018dc3080a36bc606833d192209cc2038079061612141bc8c2114f2018438987ab000a026473f8817004a382c05182791d5e056c0258e3f0cf5005653d801514ee173c06080c30826135a00ac01514fa33940288c0d067a02a47578e031cfe349c05384051b8629e46d78cfb082e01ec185848506f2056c1ea87ab000a026440b80251c16028c13c804b14ee32a412085bd01021e14228845508b20e0c0ed40599c2e0e0c2df40518136090453b401594f6005453b85cf0182030c20984d6802b3abc0538dc3080a349c6d78c0d067a00fc6498273080e01e418584851cfe29e467d86a90f561bdc0d380c50822005453b8ca9048216f41f981210f16115440b8db7004a034c706848f0d1209e40258e3f0cf501166938c0d067a00fc6498273080e079c2bd8c2100921c4c3d5815b1d1e3394028803714f210146e18d271b5e303419e803f192609cc20380790616121437b81a71cfe105c16280ba802b01b453d803f0f4a284c47284d30ef20ce4022827f00be0e4c02c87d90536202423884571062005418e84390ce61484294846d0386) (q (ReplayFast.packedGroup 6 0x3c39e860b1cfe3abc009800b005e005c00f85bd14ea11ec23185af133a1b6471f8e03006a001400d80250c6e132428483170fe6193c3d6808b00ba10f2017c0131d5e00bc73f802d080a36bc53c8417181a0cf467d807b14ee32a403984070d5211f40068a7f0192109c6e186f7034e003c01c8e3f007e1f543ec8a77181a0cf4654807314fe29e4007873d001a0d1c06b847b00ea020430686390e4a131c38f403f9b6e0094098801b11ca1e9450982ad10b21f8c2848648805f003c53c8a77001639fc01c802d080a36bc20b8c0d067a33ec03d8ca900e6101c354847d001a29fc06484271b861bdc0d3802f1c06001401f8637004a38fc00d403f807228bc01f80a10b8224342e48738807f00b401c87bb007e29e404f800e807f0c34033401394f2003c01c8013145e0052009c00f14f200e453f8a770e7a00343058043038201043268013034500e653c800f000629da018c1c1067218cc35b400f801a29ec53f8a77001e00c40ca81970f7628bc2e084ab0b6e028402a86ca801f29dc01888f514f6003453f8a79005a00c4007832d007206540cb85a9095618ac1ca899f07260c3453a87bb0e9e151c413803f11ca134c0d0879f0746068a01fc32d14fa0fc42208091053a1acc37a4039806229e437181b5001a29ec53f8197032a12ac0188a790072182c53a86e3099a08340cc800f065a29f42208091053a1acc169403994fe003c53d800d032a065c2d4400f806200b46e18d271b5e303419e8a7b001a29fc6728a79031a02a41ea87ab0dee06540cb8e7f1d5e00e401f83471b6e0094098800f0a0a00b42028dc31a4e36bc606833d14f6003453f8ce5011e0c2c2428a79031a02a41ea87ab0dee069c018806d013238fc336841719f630842bd8a7701061e4405840399cfe00e4757802d1c7e349c53c800d14f629fc0c68c0d067a339405483d50f56380c00284051b8636bc047830b090a1bdc0d38a770196014201cce03007200b40068a7b14fe00c40ca819700a612ac47a80bd065203c402585d480a729ec701802d1a4e29e40068a7f031a303419e8ce501520f543d580051d5e39fc2028dc31b5e023c18584850dee069c0ca8197013629dc40b80251c7e16dc00d400f91ca03c417c84ab11ea014c271800e80a7012c2da4051902e1e44012801a809716344d786fc807300b40068a7f14f23abc30580430e9e29d46498347004a382c71f802d1a4e29e40068a7b14fe0634606833d19ca02a41ea87ab000a00c403680a30cf610146e18daf011e0c2c24286f7034e026473f866d082e33ec0ca81970706141401c4043899a18ba01ccc210af629dc65481890b7a0abc0528038806329e40218a750a76349c53c800d14f629fc0c68c0d067a339405483d50f5600b42028dc31b5e023c18584850dee069c0218c9104e618740128db702623abc71f8030808729ec0068a7f032a065c2d48a771a4e29e40068a7b14fe0634606833d19ca02a41ea87ab005a10146e18daf011e0c2c24286f7034e010c01f83471cfe3abc0ca81970b6e3a3c01b8e3f010d010e0068a7b14fe06540cb85a914ee385c01684051b86349c6d78c0d067a29ec0068a7f19ca023c185848514f2063405483d50f561bdc0d38a7d0706123470180050b2239fc13c8eaf0086012c71f867a808706540cb85b6805b01440168a79008603d439e84d311ca003430585090d2a284c1074051808629e40018a76808729fc53d8a77009a04ca018ca7d005202647018e0b00b20b1c70b8e1f07061a9c0328e7f064e00dc7478088805b00b453d8a7f0a12191c124803114f2003453b83c50d460d0c02f84b500ae0692018ca79005a29ec0018a76805b29fc018804314f229d43a7800d032a065c123818d0c1626742d78a77103e0f140688057145e0364275802d03c619f40d1857f00a5010e018800d14fe06540cb824709d629e453b83c5009a03441cb867900ae28bc096802c806329fc0068195032e29f40498e7f14fe29f400683831c2e36bc606833d19ca023c53c818d01520f5423e8195032e091c7018e3f0aba014418286d1018619dc04d82d90f56205c1e7842706f6016c1bc8029081a123413c867b1d5e012a014ce1707061642010cca914ee15ec04a401b94fa380c00d40118086019a006c00d14fd003e26685730ac5003600687070021003653b802114f20034008800f00061c2405f4021865a004200ac6850dc217042e9401194f2004400685ad001e005453b802114f200342d6890d067225ec35b86a114620282010c97b04ba06641ee841f0d6e070448484c5001618e40fb870f0e2e0564395401194f2003c0018a76801b0034383800f14f200341b58a7d01ea23942698011065a1cf453b83570042142400740218a5a192434a854514ea01841d3811101fe08140108589001900860058a2f0f760ddc343882b059e1fb41f64011800629da006c00d02b2003453c800f00220bec0108029001229dc1a28343084a00c4194800b0f760a9419089af01b2008a018ca79001e004400682fb004229dc3ec803080131eec39e88f5008629dc0058067064200243ec8055921a18aa014c509001d008e04f869e8043003c53c8509001a027c124841305de0964350890d0a6a02b425e8b3114ee0f143e3401194f2003c0018a76801b025c031800f013a29e40108a770016) (ReplayFast.packedGroup 4 0x349c3d580111c0229d413580250b3603ec00d807f1d1e08fc71f80370e920e8413881ef07860b5418f8e7f003e0b9c15e8590802f385c1c18405002d00962de8ce504a5008e6e18046802b0e0c00a401f8cf60b1c24f801f04c21c140388ea707ad007e757807680370de403e4017834e123200ac487091d004e02487128023073c042400f82720212006c339081a089c0854009818208b2003c02b14ed00160068a79001e001453f8009065a001c28c8a7d072a23944cf83a7066629d41b6879900750026006800514fe002453c80390b5a25ec0188013121a0042009c60b0c661352008ca2f0141002601c8a7900da003c53f8a77001a00140c88193159629e41c585b7001600b401c87bb001e29e42848069002200244d787d9009e03644758022802300b401c87bb14f2003c39e85090021001601c8a7900da003c53c8a770026002c53f8005065a00e439e801714ea11ec00a87d90faa1f5c1ca899f06da063c31c84c70fe6007c29e4015807228bc0078a79002a29dc009800f14f2002c01680390f76006c1868066803f23ac027401b94f2027c0074017800a003c53c8a7f065a00e401683a706ee08140134013823a001601c802d080a36bc53c8417181a0cf467d807b14ee32a403984070d5211f40068a7f0192109c6e186f7034e))) (q (ReplayFast.packedGroup 3 0x1f24228884501f61dfc011801501461524747801e802300240028033018603040798582801b0fd453a8a7f000a002411f827104590026001806d14f1000e53f800914ee000c53c400994f629dc004804d026500260088a7b181a0cf40028781184215ec00384071a4e08fc6e180130596002406180f314f233942e1800f0f56160c67d84170ab20b144228017000a08fc00482cb018603cc0068e8f1c7e00dc1fa8e0301f600a433f8e7f003d004e00883f514f9004653b8a7b000a29d40088219026600f40224011800a29d453d801104e20b2a008ca771c2e303419e800514f61e04610857b000e101c03c8c930026) (q (ReplayFast.packedGroup 2 0x8fc27c8005003a08fc17086b5000d002653b801914fd000653f8001001200141f8800d000608fc03540078006002c0fc40018012001431d800914f2001400180330002349c606833d19ca02a400e8c210af6001c2e187ab047e030c06080f31c7e00dc73f800d1c06370c007801119f6105c53b85590042) (ReplayFast.packedGroup 1 0xa790012000c284800114f5000e001800114f5000e53f800500da000a002ca77000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x404a00400a00000804000a000000004000800088400000010040000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x404a00400a00000804000a000000004000800088400000010040000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x404a00400a00000804000a000000004000800088400000010040000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [42, 52, 82, 87, 91, 107, 122, 157, 159, 174, 183, 205, 207, 218, 229, 231, 234, 242] 0x404a00400a00000804000a000000004000800088400000010040000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j16.mp hpred)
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
  · change Q7.OrbitH7.ext p d 121 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j17.mp hpred)
