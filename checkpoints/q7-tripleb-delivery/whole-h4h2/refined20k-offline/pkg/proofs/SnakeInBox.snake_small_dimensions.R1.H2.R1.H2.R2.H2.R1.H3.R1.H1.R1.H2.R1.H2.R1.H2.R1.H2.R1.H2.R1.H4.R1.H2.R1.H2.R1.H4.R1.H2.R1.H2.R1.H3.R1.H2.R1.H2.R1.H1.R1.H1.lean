import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x2b3)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xea1a432825) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1d639c718a3)) (.fork (leaf 0x16e27c4b893) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1da3746688d)) (.fork (leaf 0xf21dc39867) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1722c454889) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0x1c631c61883)) (.fork (leaf 0x1d61ac3184b) (leaf 0x11e80c))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1d632c5586b)) (.fork (leaf 0x1be27c4d81f) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x19226444809) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x2402803004003004)) (.fork (leaf 0x1622bc54831) (leaf 0x161ebc296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1422744d81d) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x1e2344678c9)) (.fork (leaf 0xf61ac2d83b) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1da2b45282d) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1d232463889)) (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x2023c4778d1)) (.fork (leaf 0x1c22844e821) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ba3546689d)) (.fork (leaf 0x19e2bc4780f) (leaf 0x105603262))) (.fork (.fork (leaf 0x1021842e821) (leaf 0x1622b41882d)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(start h 1 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x17e2f45d83b)) (.fork (leaf 0xd219c31847) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1ee3a473867)) (.fork (leaf 0x1b22844c889) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1de33c6388f)) (.fork (leaf 0x1021e43b859) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1d62ec578ab) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1ae324638c3)) (.fork (leaf 0x10216d) (leaf 0x120810))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x14227c4e821) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x19a2744888d) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xe21a432829) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1de3b4758e3)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1e635469893)) (.fork (leaf 0x1021fc3783f) (leaf 0xf15db256))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x2023fc778df)) (.fork (leaf 0x15e29c4782f) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1d633c6584b)) (.fork (leaf 0x1e61d439853) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0x1f63cc59873)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x116a2b)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xd219c32863)) (.fork (leaf 0x16e2cc4b837) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(bitC h 53 0 0 (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(conC h 10 (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 91 [89, 75, 27] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1822e45a8a9)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x13225c4a889) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xee1cc2b837) (leaf 0x12781e))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1762b4558a3) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ca334628c3)) (.fork (leaf 0xda1ac3282d) (leaf 0x11f80e))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1e23b4758cd)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1ee3646b897)) (.fork (leaf 0x1962ac45883) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0x12222408809)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x17a2d44e83d)) (.fork (leaf 0xe21a433849) (leaf 0xb4d62234))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1d239c54869)) (.fork (leaf 0x17a2844e81d) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1c234466891)) (.fork (leaf 0x1021f43d85d) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x10ea1b)) (.fork (leaf 0x1622bc5388f) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x19e334658c3)) (.fork (leaf 0x1021c43786d) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1f63dc798d3)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0x1be35c6789f)) (.fork (leaf 0x16228448889) (leaf 0x1328b4))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xba16c2684b)) (.fork (leaf 0x17e2e45b897) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 92 [90, 96, 84] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1762cc4d83b)) (.fork (leaf 0x1ce1bc33863) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ce31c53867)) (.fork (leaf 0x17627c4d893) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xfe1ec3983b) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x1ee39c5b877)) (.fork (leaf 0x17a2b45582d) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ce33c63847)) (.fork (leaf 0x1de1bc35867) (leaf 0x121892))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1de3ac678af)) (.fork (leaf 0x1c22844f821) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1b235464859)) (.fork (leaf 0x19e2444788b) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x14227c1081f)) (.fork (leaf 0x1e62ec598a3) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1d61b43584b) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1be2844f897) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ea354698c5)) (.fork (leaf 0x18622c41803) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0x4e01c)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1da374688cd)) (.fork (leaf 0x1e61cc29833) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x16e2bc53827) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1ce39471863)) (.fork (leaf 0x1aa2d44c895) (leaf 0x10de14266))) (.fork (.fork (leaf 0x10a163) (leaf 0x17a2b44e88d)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(bitC h 48 0 4 (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x2bb)) (leaf 0x1822e45b899)) (.fork (leaf 0x1ca1a432825) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1e63ac718a3)) (.fork (leaf 0x16e27c4b817) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xfe1dc39857) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x1f23d4728b5)) (.fork (leaf 0x15e2b4558a3) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x19a324628c3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x102145) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1be27c4b81f) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x15623445883) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x11620c05803)) (.fork (leaf 0x1622bc48831) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1822f45a89d)) (.fork (leaf 0xf21a433865) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1a233c48851)) (.fork (leaf 0x102a03) (leaf 0x12a824))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x17e2c4578ab) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1b234464889)) (.fork (leaf 0x10716f) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1ee3d479873)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1a224447889) (leaf 0x106e06262))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x1722dc1c837)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(start h 5 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 87 [88, 85, 95] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1f62f45d83b)) (.fork (leaf 0x1ce1bc34867) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ce38c63867)) (.fork (leaf 0x13e2744d88b) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1021e434859) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1d62ec5588b) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ae33c638c3)) (.fork (leaf 0xe21bc3382f) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1822844f891) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1c23646a8c9)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x1308b0))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xbe15c0f817)) (.fork (leaf 0x1762dc59893) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1d21a432829) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1da3ac7186b)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x2022043f861) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0x5)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x19a32c4684d)) (.fork (leaf 0xf61cc31833) (leaf 0x12581a))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1e634c59873)) (.fork (leaf 0x16e2bc538a3) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x108133) (leaf 0x1d639c728e3)) (.fork (leaf 0x1aa2744a893) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x2023c440871)) (.fork (leaf 0x1ee2dc53897) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 3 (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 91 [83, 75, 123] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1722d454839)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1422644a889) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1de344678c7)) (.fork (leaf 0x1ee1dc33857) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1d62b45588b) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1ca354648c5)) (.fork (leaf 0xfa1b43282d) (leaf 0xc758723e))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1da3ac668ad)) (.fork (leaf 0x14227c4e899) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1ae34c63857)) (.fork (leaf 0x15a2744688b) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x7a0b40e80d)) (.fork (leaf 0x16e2d459833) (leaf 0x14d86a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10610f) (leaf 0x1822fc5b8af)) (.fork (leaf 0xf21a433829) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1f23a4728c9)) (.fork (leaf 0x17a2744681d) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1021f42e83d) (leaf 0x12b826))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x2023f4768bd)) (.fork (leaf 0x17e2bc5588f) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1d6334658c3)) (.fork (leaf 0x1021c428831) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1ca2d452825) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x3bc3f8700df1b43584f05e)) (.fork (leaf 0x13625c49883) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xe619431843) (leaf 0xbe16c2b853)) (.fork (leaf 0x1722dc53837) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 2 (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(low h 111 [112, 109, 107, 127, 79, 47] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1822f45d8b5)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1e2344678cd)) (.fork (leaf 0xf61cc3585b) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1622b44682d) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1131c7)) (.fork (leaf 0xde19c2782f) (leaf 0xced96242))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1de39c5786f)) (.fork (leaf 0x1822844e891) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1c23746a8cd)) (.fork (leaf 0x15e27c4788b) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xee19c1b827)) (.fork (leaf 0x1722d452895) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xde1ac2582b) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1d638c5586b)) (.fork (leaf 0x1be27c4d897) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ea3646a895)) (.fork (leaf 0x13224444809) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x72064)) (.fork (leaf 0x1622bc56891) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1da3446684d)) (.fork (leaf 0x2e83d03e0780ea1c82a034) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1d22a453889) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1e6394718c3)) (.fork (leaf 0x16e2644b893) (leaf 0x134838))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x1be33c4f88f)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(bitC h 34 1 3 (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(low h 58 [57, 60, 62, 42, 26, 122] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x2b7)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xd219422825) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1e639c718a3)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1da3344684d)) (.fork (leaf 0xf21dc33857) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1d22e454889) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0x103115) (leaf 0x1c634c61883)) (.fork (leaf 0x1d61ec3584b) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xca13424845) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x13e25c4781f) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x11e23445883) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1822c457831) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1d239c728a9)) (.fork (leaf 0x1ba2744d895) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1c234467891)) (.fork (leaf 0x1f61ec3583b) (leaf 0xeadce252))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1da2f45682d) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1b232462889)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x2023c4688b1)) (.fork (leaf 0x15629451883) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1fa3746a89d)) (.fork (leaf 0x14224447889) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1021842c821) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(start h 3 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 1 (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x17a2ec5583b)) (.fork (leaf 0xde1a433847) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1ee39c718c7)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1de33c4784f)) (.fork (leaf 0x1021e43a859) (leaf 0x128820))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1d62bc5582b) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ae33c648c7)) (.fork (leaf 0xe21bc35867) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x105147) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1c22844f899) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1b235c6a899)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x13a2540e815)) (.fork (leaf 0x1e62d459893) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1d21e434865) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x10813f) (leaf 0x1de3b47586b)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1e635c698c3)) (.fork (leaf 0x2022043f87d) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x102159) (leaf 0x2023fc60881)) (.fork (leaf 0x1de2bc4782f) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x19a32c6284d)) (.fork (leaf 0x1e61dc39863) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x10c14b) (leaf 0x1e638c69873)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x101133) (leaf 0x2023846c8d1)) (.fork (leaf 0x1aa2644a893) (leaf 0x133836))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xea1cc32863)) (.fork (leaf 0x1ee2fc5b897) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(bitC h 43 0 0 (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(bitC h 36 0 5 (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 0 (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 91 [95, 75, 123] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1822e45a839)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1722644b889) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1a233c6588f)) (.fork (leaf 0xfe1dc33837) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1762b45588b) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1aa334648c5)) (.fork (leaf 0xda1ac2682d) (leaf 0xc658523e))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1da3ac728ad)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1b235c4b857)) (.fork (leaf 0x13a2444688b) (leaf 0x12f82e))) (.fork (.fork (leaf 0x10615d) (leaf 0x15222414809)) (.fork (leaf 0x16e2d459893) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1d21c434867) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1e23a4728a9)) (.fork (leaf 0x13a2544681d) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1a233448851)) (.fork (leaf 0x1021f43a85d) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1622bc5382f) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x19e3346588b)) (.fork (leaf 0x1021c437851) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1a22c448889) (leaf 0x10960b264))) (.fork (.fork (leaf 0xd619431823) (leaf 0xf61ac2d84b)) (.fork (leaf 0x17e2e45b837) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 92 [90, 96, 28] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(bitC h 45 0 2 (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1f62ec4d83b)) (.fork (leaf 0x1ce1dc37867) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x3343685d09e1362484501a) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1a233c668c9)) (.fork (leaf 0xfe1ec3583b) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1622b45282d) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x10d1c7)) (.fork (leaf 0xfe1bc3384f) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1de39c678af)) (.fork (leaf 0x1c22844e899) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1f23646a859)) (.fork (leaf 0x19e27c4888f) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x15a29416825)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x2023045e8b1)) (.fork (leaf 0x1d61bc35863) (leaf 0x11d88a))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1be2844f81f) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ba3646a895)) (.fork (leaf 0x18624c41803) (leaf 0x12d82a))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x5a034)) (.fork (leaf 0x1622bc568a9) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ba3446684d)) (.fork (leaf 0xf21d439865) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1622a453889) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1d6394718c3)) (.fork (leaf 0x1aa2d44a815) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0x1da3345688d)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(low h 77 [79, 73, 69, 93, 109, 13] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(bitC h 34 1 0 (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x2bf)) (leaf 0x1f22e45b899)) (.fork (leaf 0xea19422825) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1da39452865)) (.fork (leaf 0x110197) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xee1cc33837) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x15e2b45588b) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ca324628c3)) (.fork (leaf 0xe21b43582d) (leaf 0xc4581300))) (.fork (.fork (leaf 0x105145) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x15623c45883) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x14620c11803)) (.fork (leaf 0x3603c0600b11582a048030) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xd219c32829) (leaf 0x11a804))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1422744a81d) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1e2344668c9)) (.fork (leaf 0x1021f43d875) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1de2c4578ab) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1d236464889)) (.fork (leaf 0x10a16f) (leaf 0x123896))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1ea3cc71873)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1c237c6789f)) (.fork (leaf 0x16224446889) (leaf 0x10760740c))) (.fork (.fork (leaf 0xce19431843) (leaf 0xde19c27847)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(start h 7 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 88 [86, 84, 96, 72, 120, 24] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xee1bc33863) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ee39c63867)) (.fork (leaf 0x1762744d893) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x15a2ac5282d) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ce35c638c3)) (.fork (leaf 0xde1ac3384f) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x14227c48821) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1c23646a859)) (.fork (leaf 0x13e2444788b) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xee15c1b817)) (.fork (leaf 0x1e62dc598a3) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x17e2dc5783f)) (.fork (leaf 0xda1ac3184b) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1f63b47586b)) (.fork (leaf 0x1be2844f89b) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1b235469895)) (.fork (leaf 0x12622c41803) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x7)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1a23346288d)) (.fork (leaf 0xe618c29833) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x10b133) (leaf 0x1ce394718c3)) (.fork (leaf 0x16a2744c895) (leaf 0x10d613266))) (.fork (.fork (leaf 0x2c43883906a0c818c21022) (leaf 0x2023f44087d)) (.fork (leaf 0x1ee2dc53837) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 5 (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 49 [50, 53, 57, 33, 17, 113] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1722d44c839)) (.fork (leaf 0xde1a433863) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1b22644a889) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1de3446788f)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1d62bc558a3) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1aa33462845)) (.fork (leaf 0x1da1b42682d) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1822844f89d) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x19a2b44688b) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x13a2340e80d)) (.fork (leaf 0x1762d459893) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1822fc5789f)) (.fork (leaf 0x1d21a433849) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1d239464869)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ae35469853)) (.fork (leaf 0x1021fc3d86f) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1de2bc5582f) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1d633c658c3)) (.fork (leaf 0x1e61dc3a873) (leaf 0x124898))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1f63cc71873)) (.fork (leaf 0x1161a5) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1121df)) (.fork (leaf 0x16626c49883) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x1b235c2c857)) (.fork (leaf 0x1722dc4b837) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(bitC h 46 1 2 (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x11219b) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1a233c66851)) (.fork (leaf 0xf61cc2d83b) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x2023e4748b9)) (.fork (leaf 0x17a2b45288d) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1a232463889)) (.fork (leaf 0x1de1bc3382f) (leaf 0x122814))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1de33c5786f)) (.fork (leaf 0x14227448821) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1c23746689d)) (.fork (leaf 0x19e2bc4788b) (leaf 0x131832))) (.fork (.fork (leaf 0x1021842e859) (leaf 0x7a0ec1682b)) (.fork (leaf 0x17a2d452895) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x19631c61883)) (.fork (leaf 0x1d61bc3582b) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1f63ac6586b)) (.fork (leaf 0x13e26c4781f) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x19224444809) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x2102202402803004)) (.fork (leaf 0x1822c4578a9) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1da3346284d)) (.fork (leaf 0x10a175) (leaf 0x12689c))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1722a452889) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1ae27c4c897) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xda1a432845) (leaf 0x17a2d44e895)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(bitC h 12 1 2 (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(bitC h 57 0 4 (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x2b5)) (leaf 0x1722dc5a899)) (.fork (leaf 0x1ca1d434865) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1e639c718c3)) (.fork (leaf 0x1ae27c4b893) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1da3746684d)) (.fork (leaf 0xf21dc39857) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1d22c454889) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1a632c61883)) (.fork (leaf 0x1d61ac3182b) (leaf 0x11e88c))) (.fork (.fork (leaf 0xca13422843) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1be27c4b88f) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1922a444809) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x640a813024043084)) (.fork (leaf 0x1822c457891) (leaf 0x161ebc576)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x17a2ec5689d)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1d239c728c9)) (.fork (leaf 0x13a26c4a88d) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x1a233c64851)) (.fork (leaf 0x1f61ec3585b) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xee15c29817) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x17a2b44682d) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1a232462889)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0xd159b244))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x2023c4748d1)) (.fork (leaf 0x14e29451883) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1ba3546685d)) (.fork (leaf 0x12223c46889) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x1622bc1882f)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x151872)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(start h 2 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x17a2ec5589b)) (.fork (leaf 0xee1bc34867) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1d239c638a7)) (.fork (leaf 0x1b22e44c889) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1de37c6784f)) (.fork (leaf 0x1021e43a869) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1d62bc5588b) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1ce324638c3)) (.fork (leaf 0x10716d) (leaf 0x120890))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1822844f899) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1f23646b8d5)) (.fork (leaf 0x19a2b44888d) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xbe13c0f80f)) (.fork (leaf 0x16a2cc51833) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1d21c434865) (leaf 0xb956b236))) (.fork (.fork (leaf 0x10413f) (leaf 0x1f63bc768eb)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1e635469853)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x2b03603c0600b215024018) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x17e2bc4782f) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x19a32c6288d)) (.fork (leaf 0x1e61d439833) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x10914b) (leaf 0x1e638c698b3)) (.fork (leaf 0x16e2bc548a7) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x2642c8390360680cc11012) (leaf 0x2023846f8d9)) (.fork (leaf 0x16a2644a893) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xda1ac32863)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 93 [94, 85, 77] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(bitC h 53 0 3 (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 89 [90, 81, 25] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(bitC h 36 0 4 (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 25 [26, 27, 17, 9, 57, 89] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1822e45a899)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1422644b889) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xfe1dc33857) (leaf 0x12789e))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1ea3545a875)) (.fork (leaf 0x1d62b4558a3) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1ca354628c3)) (.fork (leaf 0xfa1b43582d) (leaf 0x11f88e))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1da3ac728cd)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1ee3646b857)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x10215d) (leaf 0x1322240c809)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xe21a433829) (leaf 0xb5563234))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1ba2844e81d) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e234466891)) (.fork (leaf 0x1021f43d83d) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x110a1f)) (.fork (leaf 0x1de2c4578a7) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1d633c668cb)) (.fork (leaf 0x1021c437869) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1f63dc79873)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1a228448889) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xd619431843) (leaf 0xbe16c2784b)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(bitC h 45 0 0 (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1762ac4d83b)) (.fork (leaf 0xee1bc33827) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x17627c4d88b) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xfe1ec3585b) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x112a23)) (.fork (leaf 0x1622b45288d) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x38c3986b0c818e30843046)) (.fork (leaf 0xde1ac2782f) (leaf 0xcd593242))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1822844e899) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1f23646a899)) (.fork (leaf 0x15e27c4888f) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0xda19416825)) (.fork (leaf 0x17a2d4598a5) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x2023045e8b9)) (.fork (leaf 0x1d61b43582b) (leaf 0x11d80a))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1f63bc7586b)) (.fork (leaf 0x14227c4b81f) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1aa34c62895)) (.fork (leaf 0x14624c41803) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0x4f01e)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ba3446688d)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x15229c52889) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1aa2d44e895) (leaf 0x10de14426))) (.fork (.fork (leaf 0x10c163) (leaf 0x1ba3344e88d)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 90 [89, 94, 82] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(bitC h 48 0 5 (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x2bd)) (leaf 0x1722dc54839)) (.fork (leaf 0x1ca1d436865) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x1e63ac71863)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xee1cc33857) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1762bc568ab) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x10b115) (leaf 0x1aa324628c3)) (.fork (leaf 0xe21b435865) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x103145) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1be3646b857)) (.fork (leaf 0x13623c45883) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x12620c09803)) (.fork (leaf 0x1e22c457831) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x17a2d45689d)) (.fork (leaf 0xd219c32849) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1e23a473869)) (.fork (leaf 0x17a2744d81d) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1c2344668c9)) (.fork (leaf 0x104a07) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1622bc5588f) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1d234464889)) (.fork (leaf 0x108a0f) (leaf 0x123816))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1f63d479873)) (.fork (leaf 0x16a2a4528a3) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1c237c6b89f)) (.fork (leaf 0x14224446889) (leaf 0x107607262))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x20230440841)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(start h 6 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 5 (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x17e2ec5589b)) (.fork (leaf 0x1ce1a433847) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ee39c638a7)) (.fork (leaf 0x17627c4e89b) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xfa1ec3985b) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x15a2ac5288d) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ce33c638c3)) (.fork (leaf 0xfe1bc35867) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1de3ac738af)) (.fork (leaf 0x1c22844f891) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1c23646a899)) (.fork (leaf 0x10f18d) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x13e25c0f817)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x1d61bc3686b) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1f63b4758ab)) (.fork (leaf 0x14227c4d897) (leaf 0x126645488)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1b2354698c5)) (.fork (leaf 0x2022043f841) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x85)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1da344668c5)) (.fork (leaf 0x1e61ec39853) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x10a133) (leaf 0x1e639c728e3)) (.fork (leaf 0x1aa2d44a893) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x2023e440879)) (.fork (leaf 0x16e29c4b837) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 93 [95, 85, 77] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 4 (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1f22e45a899)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1f63ac5d8ab))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1722644a889) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1de37c688cf)) (.fork (leaf 0x1ee1dc33837) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1762bc558a3) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1ca354668c5)) (.fork (leaf 0xda1942682d) (leaf 0xc758730c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1da3ac6686d)) (.fork (leaf 0x14227c4e891) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1ee35c63857)) (.fork (leaf 0x19a2744688b) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xba1340e80d)) (.fork (leaf 0x1762d4598a3) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1d21e434867) (leaf 0x11b806))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ae35469893)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x15e2ac4782f) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1d63346588b)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x124818))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1ee3cc59873)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1101df)) (.fork (leaf 0x1a625c49883) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xe619431823) (leaf 0xf61cc2d853)) (.fork (leaf 0x1ee2e45b897) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x10f19b) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1a233c66891)) (.fork (leaf 0xf61cc3583b) (leaf 0x129822))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x2023e4748d9)) (.fork (leaf 0x1da2c45682d) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x19231c62889)) (.fork (leaf 0x1de1bc3384f) (leaf 0xcf597242))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1c22844e891) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1c23746a89d)) (.fork (leaf 0x19e27c4788b) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1021842f821) (leaf 0x620bc1682b)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x18e31461883)) (.fork (leaf 0x1d61bc3584b) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1f63ac658ab)) (.fork (leaf 0x13e26c4b81f) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x15224444809) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x73066)) (.fork (leaf 0x1622bc56831) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1da3346288d)) (.fork (leaf 0x102175) (leaf 0x12681c))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1622a452889) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1e6394718a3)) (.fork (leaf 0x16e27c4c897) (leaf 0x1348b8))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x1de33c5788f)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(bitC h 12 1 1 (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x2b9)) (leaf 0x1722dc5a839)) (.fork (leaf 0x1ca1a432845) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xfe1dc39867) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1d61ac2582b) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x17e27c4b81f) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x13623445883) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1e22c457891) (leaf 0x1626bd578)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1822f45a8ad)) (.fork (leaf 0xe21a433865) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1d239c72869)) (.fork (leaf 0x13a26c4681d) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1e234467891)) (.fork (leaf 0x1f61ec2d83b) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1d232462889)) (.fork (leaf 0x10116f) (leaf 0xd259d338))) (.fork (.fork (leaf 0xb613425843) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1fa3746689d)) (.fork (leaf 0x16224447889) (leaf 0x106605262))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xf61cc1d833)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(start h 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x17a2ec4d83b)) (.fork (leaf 0xde1a433827) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ee39c71867)) (.fork (leaf 0x13e2744d893) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1021e43a839) (leaf 0x1288a0))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1d62ec558a3) (leaf 0x1458da))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ce33c648c7)) (.fork (leaf 0xe21bc3384f) (leaf 0xca58d240))) (.fork (.fork (leaf 0x109147) (leaf 0x1e23bc758af)) (.fork (leaf 0x14227c4c821) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1b235c6a859)) (.fork (leaf 0x19a2744680d) (leaf 0x130830))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1762dc598a3) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1d21a432849) (leaf 0xba56d236))) (.fork (.fork (leaf 0x10b13f) (leaf 0x1da3ac718ab)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1e635c69893)) (.fork (leaf 0x2022043f879) (leaf 0x12c828))) (.fork (.fork (leaf 0x109159) (leaf 0x2023c470881)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1da374668cb)) (.fork (leaf 0x1e61dc39833) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1e638c59873)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x103133) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x16a2744a893) (leaf 0x10c611266))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xde1ac33863)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(bitC h 43 0 4 (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 1 (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1f22e45a8a9)) (.fork (leaf 0x390360680ca18822024) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1b22644b889) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1be344678c7)) (.fork (leaf 0xee19c2b837) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1d62ec568ab) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ca334648c5)) (.fork (leaf 0xe21b43282d) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1be35c69857)) (.fork (leaf 0x19a2444688b) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x10c15d) (leaf 0x19222424809)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1822fc5d89f)) (.fork (leaf 0xf21a433849) (leaf 0xb6565234))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1e23a472869)) (.fork (leaf 0x1ba2744a81d) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ae354698c3)) (.fork (leaf 0x1021f43685d) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x2023f47d8bd)) (.fork (leaf 0x15e2ac5388f) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x19e3346584b)) (.fork (leaf 0x1021c437831) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1be33c4f85f)) (.fork (leaf 0x340580a012223846010) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x1a233c2884f)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(bitC h 45 0 5 (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1ce1bc33847) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x3343685d09e13826c4501a) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1c2344678cd)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x2023e47b8d9)) (.fork (leaf 0x17a2c45688d) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1111c7)) (.fork (leaf 0xfe1bc3382f) (leaf 0xce595242))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1de39c6786f)) (.fork (leaf 0x1422744c821) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1b23544c859)) (.fork (leaf 0x19e2bc4888f) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x10aa13) (leaf 0xde19c17827)) (.fork (leaf 0x17a2e45a895) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x2023045c8b1)) (.fork (leaf 0x1d61ec3786b) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1d638c6586b)) (.fork (leaf 0x13e26c4b88f) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1b235462895)) (.fork (leaf 0x18628c41803) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x6d05a)) (.fork (leaf 0x1822c4578ad) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1da3446688d)) (.fork (leaf 0xfa1d439865) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1722a453889) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1d6394718a3)) (.fork (leaf 0x13e2644b893) (leaf 0x10e615428))) (.fork (.fork (leaf 0xca18c22825) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(low h 77 [78, 79, 69, 93, 109, 13] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(bitC h 34 1 2 (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x63e)) (leaf 0x1722dc4c839)) (.fork (leaf 0x1ca1d432825) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x111197) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1ee1dc39867) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1d62bc568ab) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1aa334628c3)) (.fork (leaf 0xda1ac3284d) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x109145) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1b235c63857)) (.fork (leaf 0x15626c45883) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x18620c21803)) (.fork (leaf 0x10e1b1) (leaf 0x164ec2582)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1fa2f45a89d)) (.fork (leaf 0x1d21a433865) (leaf 0xb4561234))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1d239c64869)) (.fork (leaf 0x1422744681d) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1a233464851)) (.fork (leaf 0x1021f43d86d) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1f63cc7587b)) (.fork (leaf 0x1622bc5582f) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x10c16f) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1f63dc798e3)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x102131) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1a224446889) (leaf 0x132834))) (.fork (.fork (leaf 0xce19431823) (leaf 0xee19c2b847)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(finish h)⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 87 [88, 85, 23] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 0 (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1762cc5583b)) (.fork (leaf 0xde19c31847) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ee39c53867)) (.fork (leaf 0x1762744d88b) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xfe1ec3985b) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x17a2b45588d) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ce35c678c7)) (.fork (leaf 0xde1ac3382f) (leaf 0x121812))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1822844f821) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1f23646a8c9)) (.fork (leaf 0x15e2444788b) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x1422741081d)) (.fork (leaf 0x1e62dc59893) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x1d61b435863) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1da3ac5586b)) (.fork (leaf 0x14227c4b88f) (leaf 0x126e4648a)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ba35469895)) (.fork (leaf 0x14622c41803) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xf61742d853) (leaf 0x87)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1a23346284d)) (.fork (leaf 0x1e61cc31833) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x1ce394718a3)) (.fork (leaf 0x1aa2744c895) (leaf 0x10d613424))) (.fork (.fork (leaf 0x107163) (leaf 0x2023fc4087f)) (.fork (leaf 0x1ee2dc4b837) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 86 [85, 94, 70] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(bitC h 48 0 3 (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 91 [75, 123, 27] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1f22e45a839)) (.fork (leaf 0xee1a433863) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1722844c889) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1de3446784f)) (.fork (leaf 0x106a0b) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1762bc5588b) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x19e324638c3)) (.fork (leaf 0x2d83b03e0700da1a83204c) (leaf 0xc8589310))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1da394668ad)) (.fork (leaf 0x1c22844f89d) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1c23646b8d5)) (.fork (leaf 0x15a2744888d) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xda1341680d)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x1d21a433829) (leaf 0xb8569236))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1d239454869)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1e6354698c3)) (.fork (leaf 0x1021fc3b86f) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x2023fc7b8df)) (.fork (leaf 0x17e2bc5382f) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1d633c6588b)) (.fork (leaf 0x1e61ec3a873) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1f63cc69873)) (.fork (leaf 0x15e2a4538a3) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1141df)) (.fork (leaf 0x1a626c49883) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x20238440861)) (.fork (leaf 0x1ee2e45b837) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(low h 54 [53, 56, 50, 62, 38, 118] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x398370680ce18823026) (leaf 0x1f63cc758e3))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1e23a4738e5)) (.fork (leaf 0x11519b) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1c2344678c9)) (.fork (leaf 0x1f61ec3985b) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x15a2944682d) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1b232463889)) (.fork (leaf 0xfe1bc2782f) (leaf 0x122894))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x114a27)) (.fork (leaf 0x1822844e821) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1021842e851) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1ea2f45a8a5) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x1a631c61883)) (.fork (leaf 0x1d61ec35863) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1f63ac5586b)) (.fork (leaf 0x17e27c4d81f) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x15226444809) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x610a212422843084)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x19a3144684d)) (.fork (leaf 0x10c175) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1d22a452889) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1d639c718c3)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x110619268))) (.fork (.fork (leaf 0xea1a432845) (leaf 0x1ba3544e895)) (.fork (leaf 0x1822e45b8b5) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(bitC h 12 1 4 (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 90 [94, 82, 122] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(bitC h 57 0 5 (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2d8a215cb23170d10a65ec8378884f1c3c547441192ca09aa207c7fb18461fca205c14302aa09ba201c767182e1da21f5c37716ed0fa649b8939170d0f5e1bd8b76878f24a46178926878b226c5808a10878710fc5e7844087831eac59387f0877f2a6438783bd91a62a1a1ddc26f0722229449743b996f2104c20d8073089609b21dac4af0ecd0ece59487f0875f09d43d086cd0d8d0eb63d08b0515d90eae3758766875309d436687130d8d0e9e1188bc704550e5e4088390872b211c4268b868727280c502826a872324ec49a826e8713168c49d890c870b0f2c279434393420d0a1c0cb7707160de41b5c3390676097a1b2c1b113020d0e4d2826e86831bac50286c6867f03d407b826c866b255c4ad826a86330cdc19a825e836325f40d88980862f0c5c18c826c86573ffc80742b7856e396a194c2b71cb10c8e15b8e5686430adc72a4293852635ca18dc2931ae10c361498d6e860f0a4c6b64305852635aa153c2a71ac90bfe1538d6285ef0a9c6b042f3854e357a178c2a71ab90aae1558d4685df0aac6a242ed8556350a173c2ab1a810b961558d3e85730ae467242db8572338a16ac2b919c10b4615c8cde81cf039c66242b3856632d2164c2b319650ad615a8ca685530ad465242a5992e0a941548c88858b0a94642408196d20202029cb6d00a50b0e4b18b7707420dda15fc33104bd0aee35486ab170d0ade72780011ca10ac63ff880110062014137895112a62e1a157ca07141209aa155cd3b04ea34f2153cd590de2356a151cd49176a352a0b5cd7502d635da149cd6704f635a2005cce900160ab415c8d21052633546728cf50016348c6848cfc852734446658bab1999002e15d82bf0572339c1568cd9056e33241598cbb05620a8c15382ab055e0a4c005900d2016312a005c00b18b10a4e1498c66855f0abc63842ab855631fa153c2a7191d0a8e1518c9e85630ac465642bf99d233e215dcd0d19f90a961528c7304e231d2152c2a518ed0ae666d827919b90ab607382b7198d039e15c82bb055a0aa41528c991936324c6438c89190631dc0738c7485770ad465442b9856632da15bc2b7056a0ac465542b7856632e215acca10006328a159ccaf04e632c2158c2a3055a3272151c2a705463232153c2ab054e31f2155c2af055631ba157c2af0562402c8048c488563002c62b42af85263192156c2a30552322a151c2a7054631ea153c2ab054e31b2155c2ab055a40248038c46855b002c62a42ab8526318a154c2a3054a31e2151c2a7054631aa153c2a70552401c8028c448553002c62942a785263182152c2a318d20a94153900320023102153c00b189d0a961498c5c85470a8c15290052006310a152c00b18a10a8e62f829396da316a005cb69189900260048bef00150a460048bed00150a360048beb00150a260048be9001509f60048bdf0015001e0048bcb001500160028b97000d09ee0028b95000d09e60028b93000d000e0028b91000d00060008b8f000509d60008b8d000509ce0008b8b000509c60008b89000509be5b78b6b170509b65b68b69170109ae5b58b6f16fd097e5b48b6d16f909760058b67001109665af800a84772d64005422f96ae002a110cb3d0015087e59d800a84332cd40054215958a002a107cac3001508364f2800a8413278c0054203919a001a0f2c8cb000d073e46480068363231400341a99182001a0d3c8bf000d069645e8006834722ec00341a19106000a0cac8810005064643f800282ff21d4005417b90e6002a0b9c705000d05c6381800682df1c0400341618dfe001a0aac6fd000d054e37d800682a31be4003414f8dee001a0a6c6f5000d052e379800682931b0c00141478c46001a0a2c621000d050e30f800682831874003412d8c36001a094c619000d049e30b80068247185400341218c26001a08fc611000d04762ef80028237176c00141198baa001a083c5d3000d04162e880068207173c00341018b9a001a07fc5cb000d03c62e4800681df171c00340ed8b8a001a075c5c3000d03a62c7800281cf161400140e5800e160c00240e1800e160400240dd800e15fc00240cd800e15f400240cb800e15ec00240c9800e15e400240c7800615dc00040c5800615d400040c3800615cc00040c1800615c400040bf800615bc00040bd800615b400040bb8ac2002205cc55d001102de2a68008816b149400440b38a460022058c4d7001102be26a8008815b134c00440ab89a20022054c3c50011029e1dd8008814b0aec00240a385660012050c2af0009027e1568004812f0aa4002409184fa0002045c27b0001020e13c800080ff09bc004407784da002203ac155000901ce0a9800480e3053c002406d829a0012035c149000901a6091800080cf047c000406582360002031c0b500090186059800480bf02bc002405d815a001202cc0ab0009015e054800480ab029c0024051814a0012026c0770001011e03a8000808b01cc000404380e2000201fc06d000900e60358004806b01a4002403380ce0012015c065000900a60318004804f0184002402580560002011c027000100860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080150005004600080130005003e000801100050036000800d0005) (q (ReplayFast.packedGroup 6 0xc1c17982e71a9d0b160b58d7a85530b442ca859b05920aa416285aa8b0f1b645ba458593f61b443d086368b031ffc401880510021614453826f0b6a24ac2c085868b1b1ffc4018805100209bc2c5858c8cc70e44137890f034624b2294c9a3133e14a41a1452f936a14ba2f4cf131e2a15642f4466182d2172232fcb010c2119761488b4116b5179654c83bc885b142c2f2437d86fa275a092c275079e04ac092407984e6026c03c427d84fa26ac4f34009801210b226dc9d7097507860eb81e084c321bc130434184ea0d02228c7810382349c69286a70bf204345b8431d894e0a24228831d09b5196e1a58bcf0699196602f80510691195e02a8061069119561148bbf0459194e5ba87cb18021f220abc27b089a04d40d9812f02ad1946438800913aa2d8a327c7c716e919363e28b74800f001c43c464b8002221a324c289158d191e5098b788c8b0a3459f455b8522156a069c0d316e10dfe1bf8b768c870df45bb462584f2189213fc00104fd190613e89e68827104c5bc463f84ea049231ec27b0e0d18ee139807881af035c5b840cf819e2dc2068c0d116e1035606a8b70805b09c401642bd800a0af220dc41b16f1105e20b8b78882b10545bc441988322de231cc28909b501be001806e8c6f09d43634277800e09da31aca1716f118be50c8b788c5b0a445ad462b8f862dd22f0ca0f16f1158e13985e0891f00242b142ed9002103a16ac22904562f143cc86e3091d0ad617682d51a5e34c46938d2519fa2dc407e8d111a2e340467482b485ab0b5467e8d0119d20ad2314c24f0465189e59387ab0aa9188e28b813f0aa518861c783d68c3f369c3bd8da8878b0f145bc43d587aa097a29ac0090a6a158a2c9c27111aa16f42c9461d96e203ec068461b951630c454145ab8b563252284c5091fa518662848fd085ab0b5468e459b8b3633022cac595199d0b3e16582cf1505185e44d89c312f918565ba85f116ea200c3e34613896a129c5c24611871e226c4c2460f84f217c44db86248c1b37e44038dfa8c173c4c4d38f148bf31e240e4826f000a09b22f9ce3510de38ca2f7ce071bf22f246fd45ed9d8624f476245e9935a2e1a2f3c60901361fc21bbc37716ed179614f84428bbf17c44e185dd8722163413745db8a7a08ca2eccaff15f62e1a2ebc37d17a20dda2eac42b170e2bec57845d38a9e2a0a2e8c9a3133e2e1a2e7c6070765173646d859d1211172e389871904d5172611c82288b8f08e411485c583be077412f45c38dde1d9a2d8c7270e5209aa2a9c4b90aa50c961388592855b1c8c38e826a8557234c5498910854f1b443e142a380d2024412f42938dce20043fa40e79d860c94762400b854616c414982a70566355c155800b19d2039c6788cfd1a09002e67e82ad1a12347c0058d388b6305ac6c042a39b2636442d882a31b0516c61598d5305fe0c6c177c16b1afd0ace17785b105aa347c15982ad1a1516c669a82d51a3634446998d271762349216ac2b31a0e33a415ac2a519d90ace15280e719e50a9616a85b10b860acc15a85ab0549170e2cd8cc28b63165466845ab9922170464945a99c82001c72145a79cfe001474045a59d1a235c74745a19e82275c7a1459f9f4a2a6c7d342db9fde0a447f842b99fee00247fc42ad81ce33dc15c8595055a3352073c2db0b3e166c073459f8b2a334a2cdccbd16ea17d465f45999ce60a8473845959996182466645919d7a3b447698ec31d8a3adc5eb8eae8b1f2c0c3cb8af28b1b2254488458b937e26e45c34589900620041c8457f80020b1c2bf4587928e2e1a2c2c927126216d42c0826f12822e1a2c1c931125606a42da826e8b0324fc2bd457f850609fa2bec7c916e915ee4a2826e8af32a2456e8a868aef234c2baca93151115ce2fd868d02861fda2b8cb75160a1f1222acf8908aa3e2a2b7c1a7034615aa0a5cb75029e052c3e2411996ea0464137815302de1f122b6c76b029a0464137456b92f630dc4c14569824e051434645678abe204c1f445658f822dd22b0c1cb170905363b3814d0ed5157e40b881b0721157643486e90ecd156678989b51e29155e0e481808aab2bac61b8af2857f0cb415f409f868a027c1a54553853e10e22a8c9f513ee09aa19ec33d16ed0dee5bb854106f5153e46e88df04d5124e225844d04d912362468493170915364a7895504dd048634781210d1514fe5088b788a673e245238f8a8a6326c44db826e8a5f26c44d689b704de14a63c18b868a4f2de4226812f082d14965bc844d025e1062291c73b030e2ef40c04521852e112c28fc443176e10f2287c27b089a04bc0e081568a133f345838fce8a0f3f5428c8fd689ff1dbc5fb876c89f723645038a8489db28044ff826a89d336b46e144e58bf61fda215cb19085513761f4890a89b306a413744d79f720a247dd44d5978a08a2269cf891f16293c528826e89a309bc266c8951309131658c8b2307d113067738efa897f1c3c4698468897b3d3413e8f4e89633f6425844bb96ee0cbc1bb446388c63f8a258c4631fc107860f08b75091f20043fd437986f22dda245c14104dd11fe2328b8488d32a2461f8a8688cb0a2423244679f12113c7c544658916111c25284da88c73f741468fde88c321a422944599532234c38b8a8688af239c478892a88a72c9c37787f08823259c208442d968e) (ReplayFast.packedGroup 6 0x1d2c3a848858bea033a086cd271a4a0434089826c910718dc1354881853a147a0b0c1610af921fe12a84b7091d15465bc8a931136154436a853e90fb09ac3658636909b21342be487b8be215a44bf48798fee200c400826f068622944ce4877900a2e1a43acf0b1e3d21ce03d863a90db3c7c796486b9a9604c46a440f1819a0324078856c90cf0ca47b040ff94d61daa027c04f0e8d03ae07f80eb0d19218e5bb838b06f20b3416385c4815b02b45c2485b872209bc452893090af172c54247cb8b661f2c34648558d763d844288f6f1f023e42428c6c30b42118c33282ef09620c6a427c4471709212e185831106ed21260eb87c9180e0782421c80304dd20f6094868c905f09545c2482985b20b4c2e2482396ee190c5e98378903f37646f6481b8ffa30ac40b48158b46205240bc5b71259205654c88119216309448647fd8b6e24aa3f3c5eb0ac51f9640187f68fc70e44137889705551f7e22384a908811f560eb87d50f9213441a18c011306225413785ff900617fc3fb47dd800209aa3eacc071592078426847d38a7e058431747d1844e2ef411647cf8b2e0c923e5c5b3020a1daa3e4c6e310021fe23e3c17302a21fe23e2c695180a1a3a3e1ca930f83226c081c90902062442268c365068617c426847bf8e4a17223dec237048a08b20f0c6e303c11eee315812d0af91ee65bc83e30c691ece58886168af715ec40c881d0f6515ee40a881d103e20642bd8b868f67251c13747b184d61c6c19241db83b6076436e47af8ff21fdc37185fb07211e8e285851915d51e3e593874b0b120e44373c6e70ff11e3650382af0b620c923bdc439068a1bc4304840e8ecb075c37a47638c12026434547618542266c1a2475f95222a323aec83b0e1620da3adcb71006e044c068421984322e1a38fc1851766062a08bc117022a2e1238dc71f0e3609aa0b2c16504bd0516493892b034a15b2003c145028e001a3acc59d06491d561e783cd04bd1d4e3908a828ea309bc1c888a7126118d65bc862f0c6a225c36a826e8e9f16241c886d50c991d3641d8717106d1d2e2fd88030ff630543fb43e39486291413743d587c60f241ee8b7916062bb21e9c3d307a91d2601b84928e8f00c40ae802c8e0f0a7413f4705825e0622381c861106d04e609c863e8e030f9c1f2825e8dff06045dd81828dfb062c37dc1b3036e09b237cc3a107051bde38b8a9915151bd6126823902b608ca379cb0113e62bb2375c6310ac51b7616e82df04bd1b6e4fc89fb04d51b667908f071dd63bca364c4490a0a110a363cf691ef50c8e7ae8f3906451b1678b8f288ccf3bbc78145f99d923b7a2f9ce9f1d650bde74f8eb885a30b4417b45a79bfe384a2d2cdff1c31167e1db8de88a9737546f445499baa37ba182c3051b8505ae0b58d9e8997361c6cf44c982d63662251cd871b310ede1db85a71bad0ede18285a51b890c1617883051b5d0bc60b582f11b3505ae172816b1b110a463c081c10bf109a64268291137e2a845878b5a84cf09a413341ed84d207b21b3c3b706cd0a3e1db828e81130edc04442e3876e0b8a250c4cb09910fbe26584a28657132c1f7405b8996016a131c54b04c507462a581d0858b152425042a5854a345c162859f1a590b9615282e506563462284c5f30a11135e26b86668d8717cc33346c19f0e3e5a35fcf851f2d1af67c38f948d773e147ca46b99ec63dd235bcf631ee51ad679885948d673c4479246ab9e1e3c92354cf0f1e451a867738efc8d3f3ba477d469d9d7e3b5234dcec11da91a6675f8ed68d2f3b0476b468786423aaa2d5c5ab1d550ade70f82b68d0b388415b467d9bee382a33dcdf51c1519ce6fb8e0c8ce3372c6f0466d9b9a378a005c00b1b7519ae0058db8854b19ac1528cee8cd733ac68142b99fce0ae218dcfe505710bfe7f38fea85df3f947f542b38566368a164c2b31b41002e159800b1b490ad61648d8a856719ac177831b05fe0ad41598d548cd70b246c746698592363215ccfe90571118e7ed84628a133f2c28446679f92142230ccfc70c3119967e2861889af3e8c26b45f39f42135a2cdcf9f0b3516867ce859a8b333e6c2cc45959e7e1652194cf3d065112f679d84bd0b423d1a25ec4bd1ea50c8673683208b5739bc190430d9cd60c322d4ce6906190c1e733830685ef398c17b42b79c620ada179ce2f05e50b9e71682e685a338a416845a79b8216966d583059b2e0bc60b58d8485cb34ac162416b8b3e05ac18282f11a9a34a4172416b82d635e22cfcd15065733ac67f42a999060aa216dcc8105510ae619582b905b63fd215cc2b91ff90cae195859f05b63fca2cfc2b91ff5135e26b8fb70b3e3eb226bc4d71f81166e2cd8fb50b3e3eaa2cdc4d71f7d16662cc8fb30b3e3ea22ccc4d71f7916562ca85a11e95165625e8f5686530ca42d08f48865312f47aa4323864616847a24323897a3d42190c3210646166473e43238b4e3a2a190c5a51d310c3618683210b3239ea190c5a71d110c362d28e96860f0c1c18685991cf10c362d38e86860f169474a42f785ee0c1c2cc8e76860f169c74242f78b4a3a4a15bc2b705ee17cc71f42f78b523932179c32905e617cc71e42f38b52392a173c32305ce17cc71d42e78b523922168c32105a217cc71c42d18b52391a164c2c9061a0ad46a882f6859305ac6be42c5858a))) (q (ReplayFast.packedGroup 6 0xd141a7804d00b224842498067087921fe28c850b119d212e6e88dd88eaf2b5c5698a828607124c221425983c209640f0884b16ee0e2c4e1891f073a0fac4148303119e2dd45938b23163214643bd88011141096612c8b7510962ddc1c589c311ca0e741f5830310fe2c9c59189570ead21fe467889304de22544c289b1069e142a3abc5190ef507860f08b0516e90bb637187f902de1dba16ac0310e3d078616a8b770716270c5ba887f03c20bb400187c31276232c2db8b7910361ff440b89d71166233c28588c485db270c16a8b750eae2ddc5ba887f05aa270c47285511b2a0bb44ae47578eae224e096889283c321fc16a8b770716270c0f0855100061f0c49d85b716f2206c40b88b3119e139c46288b1118e114a459c7c316f2000c5938b23054214641a2834f00b2124c21e86f10ed21d9c0808787121e242c4478a97055a14bc2f5898090ff08e432a8b770716270c1c6838703c2000c3e1893b16f2245412a82470b6a24ac48c892d13ae27544e6884d119e139c46289fd11622bdc1a28b410c121fdc3f887ff100a288c5c38a9110fe242a452c93b102921fe0808648909b2c9c42782a10a32147a16ac0cb03c2096611c865504521c940a685be83c307845828b7483c309640f089d713861f54467896912e2139c5a38b7515ee22cc45b8a0714121fdc401826f114606c449685eb0b7a09aa12cc259160a2dd212ccb770faa078416a884d164e14644eb887f0716056c4998b7913860e341c38b7504b222cc11c840f04561bc4123884f035e1102426cd9505d920264aa87fa8eaf270c1c8826f114624b42df42ed96ee24cc7b38b790a622c9c28c850713ae0fac1c589c311da3a6c77f8de51eb236fc7938e0f16ea373c3068259116608e4452840f1c461bc4176847108f6121c3bd8441052e11345fc892d072209e430a85f104da15c460680370262060a176c9511f62239c2f68eeb1d5e3b6c7cc84bf1b0621ac15a82c91b3a002c6db86711b9219ec6ee82b71be21a1c703869d1c36130417986a90b521ad475386b71d763b447728ef71e163c7c79683291ec23dbc47f8fc315ae2b4c5468a830eae0ab449685eb12c50b5628c89d716ea0bb45ba880116ee08e4494827b164e14644eb83eb071a0e1c0ad887f0a422384123884f17f2273428f82a1125a24f449c82d50c12180432d880908f611040c7884d128d20265bb8387071a270c49485190a422384123893d101214644948247109e147c1508951055a237a16ac23905aa2dd2176c6e305da18243b0895117f21804156814c909b2514369884d085520264278a9b11d626141af8361170a1bec4044951940e21e2404c4a90c7107863ea81e1101225445828b7492a307843ea895112b920260048971160a2dd213ec14310120fa413e8b86901f37e44078dfa92f31bc451882a1089125c65bb838b1386233c2738b7512d222cc4ab87f692d31f245ba45319e2614c478a496391d625f24aec51913862dd445289270b7d2556093811f130104b60a3812d1301254637189510c120bb45ba49518a321d8449385be90cf1acc36c86b510cd251e38f803704da0d745c284970c7107865bb838b138625540f08b0516e907864e1895d0bf625443f486010472251c0f085bf116a1d9c3b48939126e1c8c3be842b055e253a4aecb7713862dd4491855092ab25545828b7492ab00245ba895512ae1fdc2fd895092af201445049558f922dd24a9ca99150925461c8826f114624c24a7cb4115d9251e5938b77125214641cf838d070e2384123884f0a3e0a842df8926928b2dd436988470af9250637187fb02de1da249fc985028225f2499c38b13861f8c32f81410c2d24a65bc89f311362a4c3e94925853a10e2491c6e305d921e6447864a8fab1f5459489d70c0e21e45ba47d58c86270c3ea8b0516e91f5659488cf0faa2dd2124c24904ae213a224c505089210f2433c6b71e5a23fc4338f6e92430b64169825e923f208c5ba88e5029d24760e981d504bd246e124822a923324ac615892c922f16d449549158472056c11547bb96ea17c43dd8571028605ec2b38b870b1609f225fca99097d244e6d387811b5123fe7bc84670d763e047c8885091db3cd44e18f3691cf397444e8e5e91bf237c543484f8892213a472c9c309a123860ad82390455237e5678a8891bb2de44f98a930daa0f1211bc23d046e2e120a7cb290c0e173c0a787f6919f2bc461f8aee919b1bbc2e180ef81de1dba465c2390caa16dc3df85c29193275c49585b490ab1acc36c86b51e5a1adc1948854918f18241a248c58542230e1a2834f0c1201643f884930de210f2460c7f710ef1ffc43b48bf912a24440e78984917b09bc2ee889511772fd448748b9916a16243d748b78b120e44449c8930fed22d64eb892b0b7d0966401826f100a16244e188a11146096449848b38c12224c1a588af84de13364d884cc914b228c13785f1130226dc1a782a0914722540d389848aa3275c1d085bf12560e442f885691301078637181e116ea18042df87670ed21c9415687230e1e1e0400085510e3e00c42e248a190061ffc13785dd112a2a5c548898513522e1a449c5f1024e2602373c8010dcd0aae44d82aa91172dd42fa888501a6008c015888a911b22544bf81a712611bf60ad86fc91171714136808b0cad22262f5826a910f) (q (ReplayFast.packedGroup 6 0x37ea011cb7700fa190c1d082db1046275c1bc80cd116a16fc49385bf13ae24e449b840f0dc605344a087690e4a1c3c38e87230c021e043be816f04d60abc38f87f90002008c21585c5129d103e1c882790ae617ec593868d02861a9c28c82a1081e0344378843d006e124a175c1970e3d03360668863119e2ddc03e837916ea190c1cf839905b6208c4eb82e905d6219c2738b750c2e17d4067461796ea0c344018589125616d4446826e8b572dd440185f10619160e5ba88470ffe194a273cb27122a160a066cb7516ee033454c891505b62a6c03e8643073e0e644eb882310ce1b941238583119e139427184e71262156c150884f0a3d160e123815b0a3214844448189025e122c13c839112620a8442688a10a3d1476378840e8a0f3bcc7838f1a861b2dd43268c0d0c9d03365ba830d16ee01f4321882310ce1b9416d89d706f214745ba830d00fa190c43389d716462c64066803d1022141c1c889391682185460687ba819b2ddc03e88230c86275c1d08b7510ce2c8c18688850b062d04066458396462dd444282690199147646781dd03be139c36e852108d2139449589310b6a0a843ea851f089a2044395872f111618aa283cb75102209a41c883e9108e1852066c0cd181a185432783910b06204440a87330c921632066cb75110a2c64591878f10fa18ac32680cd01c224d439b858d0b061922186cedb00fa208c5ba82db0c86056c48a86171ece219c37289d7115a0aa45bb864307423444674886b054a24544118eaf13ae0de47938b290a323bfc2908889061a14747e1430d82b61c7c01e85ed1d36383c7118de516ea18346e78dbf10d606ec33586710cf60adc6c182b5056636d46e48ddd1be2381c70d82f30b561a742658db11b8e37646f68e031c2e0b9c1868ea71d763b4477286a11f623cd47ac8b750bda3a6c4738811060e0e442c48ea30be2193475b81311d9a062477184910a0d22b646784e70a42222438f803d09ca2042450c4010ab513961c8858909c9147656b851c8a0f3e642834889831e065c37d843904f20a841c88930910f18043f842a599fa0a92433c86702b608aa30bcb7516ee01f4321882306f224544338b75117227cc30b487d90220e4449c87ba90cf01f4321882313ae1f242df81af03562c9c49382a10a3210e216dc23905b62de44f9807d06f208a424387250aed1f762fd868d0d4e03423c7cb75110a15c440187db04de16d434686ad01a10b6e5bb807d16f20de454982db178a074c0ea86dd0f1e08e411542db96f20b6c5818b7485b701f4321882305b622e45ba478f8e4a11a2372c9d7110e1e3c464465f807a033a16dcb7700fa190c1bc882316f227cc54982db0c2f2c8c58c83a113ae16fc45a851d07222bb42fd8b410d1a1a8c1f4452985d20bac0c142db96f224a45818b7485530b6c01e82a88a3b07740ef8ad30dba2a3228dcea31d6d141e2838ef91e16219a245c15b03c10ece442857086cb29fc53c8aec8377369c0dd8da886833c4c1b08f1483c309b437d80ff806e1c7a077c93b103501f65bb80ef03c20d941ce83eb00fa2c145ba407d93860ecc3df86e505ae0e7411c8229091627f430d8469168e2d045488163124201e404d807d130206c407f8b75068214a207fc51b136e14bc07f826e8a3714741a5448b8f7e1b9411c839d0a36145c14f838b13862de43ee87c30cbe185c1a789b109151476288851d119d03fe2d980fe8a5314a43b543518a2e0a7c1a28bdd06a11b963728b0516e91b961d9823904521b9428d89288dcb1b943b7816f02a6058c490807910fa2dd228dc29f0a2e0e743de838d070e08b4128884f0bfa07ec1a2851b16e921f62fa8570907b0abc43e47dd8716270c5bc89290f860d0c32f4341964a16cc2dc88e50dca1dbc0b8816f02a628f42b88341115a222228dc22d04a20e2c4e183b30f7e1ef41c683870a3620f428d822d04a208a41d987bf0f7a0e341c385b30b722394494884f02ce058c2fe86f103f61dbc0b781530ae217d42f5863b055e097c31b87dc907b05343b388e50de21f0c2fe884f16f1146e28d850d119d17f621e8bcd08810ece126891486cb2ddc0e981d5116507860f08b0516e9078607789c306ca03bc5e28b771386075c11c822b119e14741d98b7502b607821d9c3eb004a247404581f716520d121b2c7bd04721954114822d07661954116824f0f7e27442df892b028a053449d85fd107a0d921d9c2510f7e16fc5bb89c3071a0e1c5ba87670de205345bb81e107d6121c012816308d20ecc518892d072223ac2f8897c91273dac7be4551909e10f21d9c51715262de4427843d01160a8412f892d01360e44475865b136e261212ccb75025a17c42b841e18e4a15442df814c81df03bc5828b7481df07845bb838b1386096400187c316f2224c45087bf01de233c11c8229045a0e741f588cd053e142c5ba838b13861f0c5bc80ef0006230c16b838b13861f0c5bc80ef071a0e1c2bc8a9715220ecc4584287913a2da414348b3873a24841f548b182c624823e5c2ef0635173e6d387891b510ece00185cf0c120ecc3fb86f1100a1ffc21e824911621f2a2e7c63b00f6124c21e86f10b9d22c64e989cb170d03be0018b29164e0e7414f8519068a0d3c02c8493087a1bc40778766914308e432a489396ee0e741f58829119e2ca4593829f0a32) (ReplayFast.packedGroup 6 0x2062fa8080899719a42654a3390de21841d34a2b960a2bc2512c79f15d926ae79689aa875b28241d64a218b7e1d9a323c64716f1287642f814490f72564582879710f528464ac8a108c8f0f8c36a864694331b4431b493793fa24da50bc7dd1152219a50ac7790ed9284e43787d094230abc4e544e783ae139a4e5cb050f2e272a507c3d907b6097a088cb75022218aa276c0c3017e1e4c27648cb919626d2506c15d1111281617889bb09d206ec6ca49a99e3612f64d48f2b0979280652b8f8a85b71de416d49fb90c220da3d4c7a90f4e09aa00fc01f003a04345b8486d9e1621b44d546c59d862f5c76243238d8a0c8a4fcc5bf125527d63938a01150527c64698a9b15191fd63fb8c110fe927be5898b7493db113409b85fc93cf058c0b3825e81ab03545b84565855a2a0a088cc1d0ac9042e427810b0222124a4f2cde50c1a278e6f68e0281fb2dc467e80fc90e300dc0db818c801321c400440a18872028422049e18eea1b8c3b745ef96ea200418644219c1217bc6f28dec883f107c210834493bf0f7c383480f819a203c137445b88b62e12386c70d0b2520666fc88191bf5071e11c81848387070c0e38b8493bb026431d49db934e3dba4ecc4af0871273e257844093972ca457b49c9813a0d2a4e3c8b3000609b24e2c00306b609b247fc9b104dd23b654c8a8e911b2de413586db1119238643787f890832dc442088df806e03422c3c83b10820612098c1310b0e2de2462c5ed1d99073e4888103039e09ba02ec0cf00ba0342428c5410f1d05f642e817c8ebb369c6d481c1039209b238ac09d068901c60c1807103091b0637886ef08790296052826c8d6f21943ae46b59ef21aec361846313823e047c885a10cca12c45a788c485cb059c0c140fd854a0b9407e8d108a6718cc38a85bb0eb1132629e86f2860b09ec137407d860a3ec403e430596f23ec47c186c10a662142154c8df1b2a2dc41548cfd099213a445b830486533ec447688e11d7a1a5c26086a90d6a1adc47f8f6f1ec20ca47968f1f1e163bdc2c88ee48ce33ec447688e11da63b94766867093833ec447f45099f621422465c8ed0d690c8e47088ed064516667d88598897b23b425e466991be19a2168c8e705a10c1e47383068b53239c2d4468791ce1a1a164c8df05910ad646f82b482d7232c46f816a8567237c159459f91be232c2cf49bd9196237c26449bb91be232c18242f191be232c17842e591be232c17242a591be232c15243b791be232c1db8dee8cdb002c33646c39f621b0a26bcfb109ad166e7d8859a8b433ec42d046b991c21ae24dac8e10d6d26ae47683288b2b23b47998594935323847af49a791c23d824d0c25f057e0a741a2481d830600cc0c4447388e62a6c234417984d60d74447897c82ef05dc0bc825e9033207440c826e933b0e741f5498f847205a40c1498d90ca1c8441b40d581aa2e64069498b915621e24c0c97f184a26021aec95f12c209aa1aac35506ba2e122fac5f516e90b1e16382cd04bd260e0b185c892e32c9c37787f892d32d343a945d78bae2dda3b8c8650ee114ce7c88f930a663de47be495d849e08b24abc4630cca12c446247f38fe630743f8494f86fa2dda4a3c5b11505250646888d504d51e663cc8b7490af2a6442b49378a8e14f42aa493391a62a2248fcb77059623961c5842988520f5a335ca931519002e46f866b001606ec6ca400b8592002a470cf5914163d6a46fcd4911be35240988d4a91bf2de42c38d4a91970aa45b848c59fda0ae2461c253122922f602a805101a522ee21c843d0176213a025c167009522e60b484ad091122de30f8d82823b1b8c3c0876e8237059c44440418be226dc4bd402f823a046c345402d808200bc01648b394be297413748b1895e2a1a382c1b30e0922b61cc8382902f0a8414f893b102d1966496814d0721195e32c865701ad228659389fd15ed22462578a8c81fb349c07e8d24911b224429f488b853e0e741a744ed84d613b437683a88097012c444c03100591a4634880ed0d1521f65bc826f0c6a225c0f2891090f72ca4467486b965214641a747e58bf61f92433c5bf055a051242ac39d13ae0e444648750909b12bc244461796f224a454987c30c2d211e5918008907b0e7445a480b96ea200436a857c8cbb2a5c32e47dd8b7e249a36fc26b055a1b7c41e47d58c560554327429b853609fa3ddc49307851a9604788728a07140c27a84f28d471a943518b868f1f08e40b4822a8eef2ddc16b8737873a0dda399c43908820a5c397c07504d91cae3ba86e30edd1b961c888bc8ce33b8c77c8f0b10a9185e1c8826f112e24422a8cb270dcd143645d8910863f0c7c13644e78a1a13ca046c08d10e5008e11c80228287048c0a1868c8253145c09442db8eea09ba0bec7770ed501f67c186c110a200967c8846680472ddc03e864313ae008c41182db0caa1efc1bc80250b7e05144958229045a093c2df80830ad21efc243846911e223ac4c1412985421542041c129023e1a32012c9d7074216fc49381450ece170c13c85730fba1bc41508519087a00dc249402396ee01f4411864313ae0de41d08023178a074c0ea822b16ea1b74012891d0106245445a85bf0e4a11a40a28a9b152623ac43d8b13082605f43ee402380462c145ba440f9efa3e320b7c135089a0f0a066cdf91016)))) (q (q (ReplayFast.packedGroup 6 0x16f419249b58d76276c4da4b8b8b36255a5c4c9d70cb52e0e1a0826d17033c4c1ad8f1496ff2a4c4698a8e938b13a445b8a04936b3e047b58f911efa26d44ab48999e263c541a089c50a6105b65bc889902d906a60d48b36820b1e043c4826e81db03b4082876a93c304744f0818896fb2c145ba4b7b939a24aa5b9c2bf07d5267651d899c96df1e5c59388ce914f229c1374b6d8256263a5b5c13103112da637384e4966f24b45fc8930966316f43b34a73928609ba11ac235048e08aa48dc2351235271e08087688f9712f47c08f6b1f223df426b8f8d08c6166c3e586658cca12c24e0c4f509ee2e12059c0b316ed1a7e59b8a7308ce3e642a4854b1c061a7a07ecce901f901f659b85a900fa27044e34a05966233a450246b5966e1ad2338ca73166e19c2194ca73166e0ca2154cce916620aa25b3cb37138117e653985f88d4329cc35044c194e613020b5cce902d5167e6748b310b3d26f667489bc937733a459889ba85e333a417842a599d20a92274cb3109d10ede5988ce9076d002e598800b1b96378a231cb3708c512c659b84b096cb29cc7714b63966237225b0cb311b8d2d7e5398ee496bb1c845498b4d13e6234c54748a7914e1d445fc892c8acf09d41b543978ace0e5c1f44b5b90ca210e2dc8a448c7f20044214417825618fa209c9d10fb902ce1d084ba815b105c05684130166105a4abcb3709ae255a5acc91d0de922ce22e827911652d5e54d818496ab0d4c13649d98a2e276200ac6d100292d4e2df8b51824205125a7c9fd0c352d2e2df876a969316b43e745a58b4a0b9a59dc03b16752d164fe8626967f2a6c5424b3d9606289259dc12b1673126c0c1474d952627cc542407590c21e443a6407380ea01cc0c546c58d8a3aba59bcfd50a323f5a336cb311b9219b2210cdf3084128be3788519145e17f259acb4d13fa2bca599c71b10ca20da0b0c17302c1102e315840b0c9d04e60958138966336f43cc8dbe965b2ddc1c58378965715043304b25806a09b257ac5470a7a2bd2521c9db1f0118be390861a82db2de4521862e82cb05b40b24b1f8b4e0b4258ec25f063201e258dc34d175a0d3a58ac24f02d208e429d823296272ddc1bf8bd50c852c3e6938d250d621abc5c34b0d96ee0e941bf4b0b99d203f254ecddb1bda2a72584ca351d752c1e46c88db04d52bae12f8add81360d1256dcb79152618ba4c8c3d707d6270c51d898493130d0c4c489910d211c9e393863695a70e1c1eb4ac381262b0a172c03105c92b3e582879710fd0c161ad89b106091c5628b8714958f0a844964ac585ce380c70b469f8b4a169c17382d1146e3a9434d85910d3d2b0e1b0865a95832aac55c44eb89e213ac1144ab989261b02527cab915d5239e09881828d3f3b9434f8ef70d523c2c4658f1f149e1ad209ec13d02490b9e47382e685a3239c16842f391ce0bca342c8e70d090ade47382b6957f0a7c4984abd8bea2aee582897c9573307c57a4ab78a2e02541a44305860a09b255ac72110ca1daa559c4ad12552ac61568a8e955f0a7c216806d08712ab601b81c9038d2aae1a7805906892aa6285851915e52a9e01d898e954b031c06185bf148928664fb8a188c17182c77f484b9c0e1084306884a91c308ac26a88e092ef0d042988003092525d63d58b4916462bc22d1c3910bba168c4084141828225dc4ba81ce88bb117422f826c942b16dc50a47a990be1ea413586e90ff52a8e2df88650299252676189491d892a767028dcf0a95271e7b28f6a863f117c4e340e79d863b14073831e95032dd42f587a50c551de62db87790ed528e63cf86b6938f11744e3488380da110a384c5b914711b3e05f80c30e121b3c374888293b304fc4ec43a98de20ea23d0c7a10f4a09aa31ec6d310021dd431e481b81e2206a53dc6ed0c6d22863cb88a094f302741d0834491cf38941218e228567239c1598a771b390ace1598db494ef369c6d48bc31b2929ce76d8a3b1db129c65ba8b030c55220e36d888294df1a9c356826e94cb27cc5bc4a638b7609aa530c38d14bb0e1c5c24a598c6218cc1354a57837206d45c24a558a8205d41194a5196ea2c143cb830c8e8b154c25c829f17c210ea3a0c7410e8a18aa527c9ab13b529366c184cb1b6236cc0dd8d950945292611c84d589aa08aa523cb270f2e1b9c42187f8948b0ab43b34a418b7e28e251fc86f049a1fda51ecf1b1e3a182c77f866694770ccc5bb4a3990d2170a4dacf8d0b3519f658089a68ce719f43398df91bf637c45e48de4802b2de4581853e801f003c00a82bf05320e741a249a795da308c57a480d8c6218cc157474f96ee0cb44ce427d901a09f2019cb79082e06240c1803309251ae63a78b748b2b165435c43078b2a26d2173c2e7060d0b261648db491cf0acc6db46b9934e1ae22d4c9a71ee10c862d488e706423ab251bc5a91d5128d62d48ea68f0714c43c387830bd1090e1218b708c8f032c32348498f3221224e5c959139513262a384c8931723444c54a0d96ee0e74160837e92a323644a848b5873a22d2464c39d1191218e5e388628f7f1c843df47618a321d823b2c53d0ec91bae3ce85eb0dd513e64f784f889db031c276470d8092283222dc59d0e1911567c48f8b08aa116a388c1d5066201e22bfc3cd065a0a742bf45f78f361b3438886368bc71e742fb85e30dd5) (q (ReplayFast.packedGroup 6 0xec74d8bd11ece0fe45eb43e79c1e37943068a0b083a3e243cb8b7718ae2dc407e8a4d16c22b3c6c182b5056619b433982b71be2381c70d82f3064204a475782670bda234c11c8f27085e3e641f38b7104722ddc2eb838b007622d444288ef11ea2aea1f3ce9b17a23d9c2bb83f907ea1c945f182e5045606243aa80bb00ee2fd45e442678bda08e47938d83056a0acc3368673056e37c47038e1b05e60c847cc8b791eca2a4c2bb8bd1078a1c9474d813100762cb4174818282530c2c39b40db96ea142c3ca8b77065e14f406d81d7025214f40eb8a0b07962de4549826716e104a62738b0502520a7c5d9412991a62dc411c86f514921ef43e8872508e621bc05d85bf0af21d9c54986f116f2149c27b83a7054204a421e8399070e2d5408588de874f16fc59b8c5d0cb1099e46987bf1511036e5bb853d065e2dd44698b710472036c0ad8655122a1e640ef886f032e008c0d3ca0b07961c045bc80311526226c5888c4c81b72dd45bb8c6f01b62dd45b881a7065e14f44698266858b16f432c42678f3221a401141a791a614f419787d10f2e21bc01140db96e208e429e832f0a16282c21783cb07ca0f9c5bc8a9311362c442bb853f0e4a1efc09885c7074e077c5f1803105ca02ec62884c300ee131c26782c504ce09841d081a7068a127c06d838d01a131d6392822a954b21a45524c6f8a7a0cbc5ba8c6f16e2234c4348797004531ce4e0841a98e316cc34a4c6f8a7a282c1e58b7915262dc44698a8918061efa044c089010131b64f9866a88a313a42288da897fb349c6928bfd021931065bc8f6708ce2f0a5d9c50b03ae14f41ce8add16e217244c1892118811e565bb853d065e10c45ba88d30dc21e540ad8b7104721724519879900451e565208869055a1e540118b7088372de420d8bb3082931ae0e1826c94c717c44db898083b3275c42a8c6903b2298c4954c6991ee0e440ec872698cf27bc4be4baf975e1962632c2a1166d318e01e81c68483126427b824098c3094c1194241871a09042ad40ad96f203e407d80ad067d317e30086ea8603058c0b382bf073a1cdc18082d31835317647588f1127d069e16381a698b717b47664c59969a289262bc5470a7a2c145764c03873a20a425d429398060a4a175cb0516dd082e0ad820b05d5315631f87f888a3360c2284c5397f2314638f8c4d16222de2627c00514dd313638f818b026214fa625c9e7045115ee6fc857b1bf504e60ac81389883058c0b38c4113cd141e28384bc989301140674c478742190a5cdc1b5173531162d48f8087070e7416083828b3316645bb4c4385a22f4c5f685a694e73b0c762894914e5310618c827e815b04bc0564b3984722ce2462c8c516c92dee75b8c0896ab2c6c5558b5482ff2c645a585bf02fe10ac1f48b7a98772d344f988d30cd530d6018825e954b1ba45524bf587422fd2619cf131e2a30be1ab835f170930b63c0871e967300ec59c4bc99792130a615c1af1b2906a60f281a89853043c085404b85b2012a228c4e9140a11446d34c258d821d9a611c2af084b0ab430d4423884a108c22680a49827059c0b182bf1826279a3f7ce1b05e51f863f087ef119d30861318260983f0d541a34c1d9f1211747c54c1b82ce058c5754c1986c20c1260bc0fd094530566d88b608a472a1c61d8a82838307042914a659536126c5328a8a98270b1c3834c0f82c604f2575c2bf15d519f64f9867c85370a7c15f829b15d530361488da895bb0cdc56e4c099d9a2d92602cb050f4a2bb25ffc03b038d239616088e497fb09ec5374bfb96ee0cbc39bc73716ed2fe601e803b12112fde7898f1517060d7c1ab81c297eb02641a24bf39512306c5464bad91a62eb25f8c4e91bb52fbe4328a2097db13a42a546199e263c541a083048b330e842eb44b18b3218642584305936e0c125f5c54b163d2fa625e8ea31e363adc7838be59d9a2d947794be3815602c40c44bdf91362b6a5eec5b30ed12f5e1fa818897a7369c6d4875d04f204125e8ceff1be2212c70d82f3146a37b4701869b17973aec70b8ed105ce2d7c75186a11d6e19c25e4c26104ce133a5e1ceff1df2255a5dfcf7d1de63dac78389a8977b385c1734bbb89d2376c6f640a5869e2aac052429985320d124abcf0b0d661b6446589ab0d76276c7c08f910b42255a13fc29904fd2ed61aa808f06992ec62fa897c975f0a841a24bad93d215dc60d866a975715dc5bc442988522dda5d4c89b160224fa459cf8911663e2a5d3c2a10d812e9613785b70ed528f677a8f071dd628f25cdc23f030927fe41c883f0b0e2e1c1468a568e4f296413585bb06491b864ff898a8c9f193c326824316d51b2e38b88ec8abf226c5498b9a83b31b2c37087268273076409c43978abe0e5a5d1c6d30ca5228658288a087070cbc1c58382861f2ddc1bc83d706d60c3c444414187162a4c58887b30c2217ac5838140974309ac301c6030dd52e7e5bc889b15262c4429f4b9d94b20482404c80310112e6e36a8a1a8df317cc2fc41a7865e0e2c37c41a3834e068c4c24b97934a2602569c39915a52e565938b7d119d28965828a2494732d3451c4af995f2233a476c8d311d92e4e3d686e90c6d089e437822682232dd458886d7022127166ca89c497231e5c5ba42a796220a9a3fec0f10ff92e3e38e86e9143127164de89c4971b) (ReplayFast.packedGroup 6 0x128c0fa8373116a1c1c47888eb13ce2ec438841f582b617b475782f5054221a41d340b596ea383c06d807d0a2e373c5bb82671d5e17b45b88547015e3c9c14d88d303d23de45bc852d017208e45828fc31f3216fc0fa89d717b20dcc1cc88b50fba1c1c49d893d126a0a8440c80b516f22dc411c80fd006207f438f86571b522f4c148844b14c60af205ac91d046204f4437824d048a22ec12f884f0de207ec38886a508361da41a485f5130202d418280ab155907d606d807d16e22ddc5ba8547075a02bc1338f270bda234c75781e91ef22de407e8239160a3f0c7078dcf1f320ca450381f505420a5c14e8817166e24f449a8bd3103207f448e8231027a21bc126825f04e60ab41d381e685eb059c0b182bf1b060ad4159866d16c6377433982b70842386c17983210d3a2de428b8715183634442bf84511d36152451a8ebb1da22d7c3508c4116ca3b3475b8ea305ce385c0ffc60d1c0507f66c182b5056619b45b18ddd0ce60adc5268b611bb2108470d82f306421a745bc80310e3e067c6ca84a309d215247018e1705ce28dc75d8ed116be1a846208b651d9a3adc7518e9b09360e2c16682f483eb2dd406d807d0a2e2ddc5b88547015e08e41fd8b7501b601f45b88b770a8e02bc1948517053607a45bc852d017208e4582827100620abc38f85eb03ea2dd406d807d0a2e2ddc2a380af053607a45bc852d160a09144c081ff03fa0d1c1ab88ba83eb08c44c081f703ea0d1c21e844906c20d5c0e1849287f70fec5bc8517178a04f415f81ff06890fee11881d503a607dc4d043298a8e2c144d3429b8a8e2c1450589a684cf2dd406d8b770a8e02bc5bc807d0a2e0a7c1ce826702c6059c60d83cd0251099e5bb8b7501b6151c0578b7916e201f4133839d053e151c0578b790a2e0f3c1e68aeb05b20c4c08d42678472099c5e2813d02520b64189811a84cf08c40ea81d3124204a4189811a83d3151c58289fd15ea301430d8a2d12a20ab205bc38b05e902d605b80b51709051e0a389868253145c14f839d05360b4c57540af875a27cc3358c05160d01f606d8fc31b060ad4159866d16c6373c6ee86731c1e0adc5ba8eff1f32379430682eb159e1e5c6f88f791c0e386c1798321025202bc5b880fd047229345b08dd913ca385c1738a3700fa2de47b3846716ee3c9c46985ed03d22ddc7938f6716f208e414f831106560c2c1898e9b0e9e0ddc2148ad302363bac7518331057e0e3419489e7130601940338341045600cc2fe88bb07f601dc5bc83cf025610543a4818a83d33abc5e88e9b0afe0e2c01d8429019e0b340f4886f00460cc415f89e7167501f670782390f2e0bac7e18a9316ee099c198832d13ce1724115823916ee0cc419689e7083a3a6c7518d831856128c7758f270c1a0ad41598b631bba37c47038e1b05e628dc3368673056e0c845678eff1f3217b434d84c100fa234c5bb8bd9065a0cc44f389f311362a4c11c8b05053e0cac18583130c4210a4569811b1752314c1c682bf0c2e01dc03388ba80fb3abc75d8ed116be3bdc78586b31d6e3b345b28ef30db23c1c4d5859500fa12f451e8f1b0bf23c4c78a8b810be626c4621441d96ee0e2c01d842905d20b1c0328182865723945bb42678472234c011846910de31d20e4c869004502be0948d83056a0acc3368b631b9e37743398e0f056e2dd43068de51be2381c70d82f30642036c1758f790f2e2b3c7e18eff1f3202e45bb84c90a8e2de47b3846701fa29345b08dd913ca385c1738a370bda1a6c0e4833106ea0dbc7938eeb098202bc74d8ea30b222d7c5e18ef716ca3c2c76686b31d6e0bdc4658eaf05a21ad425c85a713b636542a589ab0946099c27441c99b060ad4159866d16c6373c6ee86731c1e0adc5ba860d1bca37c47038e1b05e60c8407e8a4d16c237644f28e1705ce28dc2f6869b16e2036c3cb8b7709922de42338f670a5a151c0948b05119e2c8c58c82eb1ef22b3c7e18f9906563abc75d8ed116be1a8420e8d83056a0acc3368b631bba19cc15b860d1bca37c47038e1b05e60c8407e8a4d16c237644f28e1705ce28dc2f6869b1d763b445af86a116e208e467e879709922de42338f671ef22c1424d838b0076149c02e8f2717862d947668eb71d4a0b442d3854b07ce3654251886909d211446d38da90eba34443c281c905221e2c14b83a10b162b04404441d9d363a8c75b8ecd16ca3c9c5e140af96e208e45bc849b0076149c02e80cf05ea098c1f38081015e021c25084c287cf08e40ad852103c10cae6c182b5056619b45b18ddd0ce60adc6f88e071c360bcc1908a370bda1a6c5bc84671ece3de47cc829f09720e744458aab1b2a098c2518e9b1d4616445af86a1062e13a42a585a705a20bdc62d8b651e4e2f0a18bcda71b521d740e2835306b2184a133c9130b9e14c478f426396f2126c1c5803b0582149c18b82f483d31f4411580451825079e156854f08d104a606d8b750f2e282c5bb8c5702520cc419689e716e208e42e4822b00d2078c05d82bf03d2079c018832b0942098c1f6871f041602c403b84c300960982094cb7501b61e5c5058b7718ae3c9c20e8f891b060ad4159866d16c6373c6ee86731c1e0adc3068de51be2381c70d82f306420bac7bc8fc31f322dc407e8239149a2d846ec81291d5e17b413383e702b6245432a820b032e))) (q (q (ReplayFast.packedGroup 6 0x373c3068bea86af0d841ab8c6a8d63035c06885f50f651abe2fc895681f703ec5bc406f806e01ba17bcda7038a36a207bc2f70bda3022057c0f501f203dc05746a18a7a2dda343cc0d1b4d1a167c4831f1f1504166d381051b5112ee5bb839d097519b65bb8bc71805195606387ad0d9d193e5bb8541123d0c863428320856f0adc19046478d0a1a1a231c2b70d0d0bfe23182fe85df118c177463596be1a822fccb5f1df117ce5af8ef685930b245b142b385662d8a179ce1d05e5178e6d98b6084331ac435386ad0d5e086431a45db923a2c72186c30d0c9d173e3d086de8b8f1e6438144c98e5213220fac1f516ed16be6238b768b4f2b4c5bb457983ae2c52089cb71006e044c06b454981ba191a295c3c902be124442642e191ae0b820f1c79903c50fb650583ec82730f6c09c42418a560902299c793171d141e46a8532899f257c4a840538b82014a264c5bd10be170a263c5b1160e2a1a17ec5af0f9d0be617c82fd06ed11ce6938d25189e0432153c2a716e910be4308690883b18143f3441b94963e2a20ac85f0f2220da1fdcb77065e311a1e6ce030b490e9e0eb824f0bb50e0e409826e86532de4549889b0a7d0c5e4878c31120d0c1648288e908d10c06775850685eb093c0eb87d08537275c2eb41d98b721d9a0d1cb2f0c0e21a437787f280fb01f45b881a316ea316461d8b7916ee0764198832d05350b9e442898085372dd411c89e718be20343908a09169a2c1c1578a8704e216e454d825f0f1a04ac01e818283b301f40d18b7518b228245038b4d03b20a6c15084b911a62dd459b8c5f058b234c2d8872711ee22c214dc1d9034601f461d8b7916e22dd462c89fd16ea1e7c582887f1416147c2268a0704720f9c14d8b7518be16c214dc8d31412281c62f8727007a195a0ecc07d03462dd462c8b4d0e42234c54381d905420a7c14d41d980fa068c61d8721169a07644698a8716f22ddc469872116ea31644fe8a0b0f3e2c1443f880d10ca0b145ba879f18b220344328a91152e1c84582887f073a222c1a286090dd60abc2dc8325156a053448088fb12ea14bc4c242c585362a8c2df87670de210f416289d707422d42162c34f0c86108c4e18a630006228c13741d980fa1c840d18b7518b22d340ec82a1053e234c543829b91a61c844068b37154616fc47b83910bc61e320ecc07d03462dd45b88b77044a2d343cf8c59101a263441f8865140e28243908b05119e30ec5bc8a0b10fe25d462f8b07055e2a1c5ad85b915362a443608ab502fe2ab41ce8422834701f45ba879f16e22ddc0d1876503b107f64788962830f06245cc818683b3068c25c82c516ee0cbc5b888d305362de403e81fd0a162dd462f81d9169a15e430d8a9b140e282429382390e4e0f9c01e88f718ca195a0ecc86118be10dc37082e710c21d2c5f98c6903b228c459b42e79452289c5b48b3683b32184197850b17e607646348345166e182451687f2858300f440841a3858a2ddc5b8829b16f20b04120832f11a601f40fe8b7510ca0b9c2f885eb18020c045a685790c36203415782390b720c945a481d7029a240447d88f704de140c4c281a305ea2cda180cb7500fa2ddc16282e7180217ac2f88865065e234c5a685790c36281c56b880d055e2ccc3e485b9064a2d243db890111f623dc13787f7116a182432d89b113090bd60eb832f0a16222c1ab8613048a0c0411942eb873a0d42173c8d316ea317c5a685790c360abc40685b9064a240447d8aba85a329345b042c58e4201f2160c53d16ed039e14f839d11162aac131831701ce3a6c274869b1d46152c2c885a716be0b443508c4105ee302214dcc3b00f9099e185873683fb282c1e58b791526234c5f941f585821cda0f4c53d070503f61578c5881f7213c63940db94160f2c62c40af81f602ba05ac23902c62cea057cb79079627041dc407d9b060ad4159866d16c6373c6ee867316ea3bfc7cc8e0f056e036c7e18b0500fa145c5b88cfd01fa29345b08dd90842386c179832116ee02bc524872502b6365425188d308d22a4c5bc8f6708ce02d461f8f2706023abc2f6869d03d2275c1d088b51a2224ec49a88f90b7e11443ee88191d3615247018a351c2e3aec1738ed11d462d7c75b86a10ce23de45168a3115de1d9c3cc8a1283d32ddc5b8807d015e292428b80db16ea373c67e80fd149a2d846ec8d8302b6365425180b506023abc15a82b30cda2d8c6ee86731c1e0adc2108e1b05e60c842f6869d1e4e2d1c392816302ce0afc469846915262de42338f6715222a5c2398eff0bae3bac74d84c1146a3aec7688b5f1dee3c2c35988cb03d2145c21783cd183507a62938fc31f3216fc17586b513b626ac78f88990bd221740a640b594921c940b1816711a611a45498b7908ce3d9c6c182b5056619b45b18ddd0ce6383c15b84211c360bcc1908fc31dfe3e6430d8a0b13fa04a47bc8eaf0bda1a740f483a1116a344449d893511f2114440c8e9b1e4e152470180b483d33abc52487250c3627f47bc816302ce0afc46984691526056c5828e0f1f3207a4150829d13ce2474139809b0fa20abc32d8a6310de0b120f4c5ed1e4e0bd205aca35179502be5ba80db16ee151c0578d831b9e383c07e8a4d16c2376467e807d160a3f0c7cc81e91ef2099c4698f27053602d4392815b02c6059c2348d95057e) (ReplayFast.packedGroup 6 0x15d430d8a871ef2282c54d852701cd03de6c182b51b2a367458584a30bc637941598ddf1be2212c00586731c1e1fbc19085ed146a1a6c13e8b7908ce3d9c04389591dfe3c9c51d8fc304ce3abc75d8ed10c6a03dc2188be71ef23e643388eb71d462ef45ba89e51b9e376207bc27d010e25844af82ad16f20bb47cc8a3b12b2099c75784670bda3bfc7e184751481039e6f28d83056a0acc6ef8df11096002c33987ef064217b451a869b16f2119c7b38eff1e4e2ddc5ba8dcf0c1a37644f28bbd1d46164431a86af181203dc75b825d1d5e13a417f84a70616039c17b8b0d0a0a2972176c8d3010e25844af82ad16e228ec1338b7708f611f4235885106ee21bc4eb88b516ea16242df87dd10ce2d2c3d783b5054209e45568519157109f60438b7712be258413e85410a8e0ab4469874c84fb2dc40438b7712be28ec4b082ad11a62a4c4f98437151e11ec4288ad1168e2d041bb842910de0bb44eb88b5138624e41c8827d0f5d054e5ba86e310021db40a9864c8d6725844af8ae515be109221bc96112be0ab421b45d19bb227922bacb27126d11d67078de51b060ad4159800b16ea183433d84630d3a373c6ee8df11c0e1fbc51a8ebb1da218d47b38f271b2a36747bc86711d6e3a8c5de89e51bb2178c2518b0a886f27cc2bb40899152104a043c08916ee021c5b84089811221ec5ba4435960e15d218dc3430f0e17420f5ca8d08d21c8c157408980fa11dc044417f87422c4a044c07d08ea3bfc2568be709563abc0bf816908f611ac5b8823916ee17240f5803b154e0e2c35a805d00ca011404481e283d72dc45c88b951ef2234c70781eb02d22e44428886f04722c04549889b08520d944e1831b094107ae5bc852708ce3d9c5bc85ed1b060ad46ca8d9d1616128c2f18de50566377c6f8884b001619cc3f783210d3a3a6c51a8ebb1da218d40b48b7104723f0c5ba8dcf1bb227945de8ea31d6e30242fc8f0b0d561b6418386bb1dd63bcc7838f27085226ac1c689db01fe3c6c3e54089811207aa12ecde50d65096621b8453086a231a0bfc07d16e2247c03e8b71047211d45a684ad08d62df44d38a6908fa234c23d842913862d344d3880d0f56263446789750e42217c5ba8259107e09740bf4259917e25d43d5885f16ea20e441f84c50baa242c01e8183030a04c408e878b04b22e92066cd83056a367458584a30bc637941598ddf1be2212c005867313762a7417983210d3a13047bc8a351d763b4433885f31d6e3c2c75186ab11962d9c4ed89ab1e3e0d045c088990eba03342cf85a48d4f1a9c31244518bf61fea17fcd1108a10ae617f82b8810f009c3be86a1010e12ec11c8b7916ea0f2c46b8829045a21bc19d87970045021e3ca875116ea01f404388688f2b1d445ba807d11a627441878b050e9d021e3cb80868efb234c350879517f61d4403e877c8f2b1d4403e830b10be1c8440d8b750ada1e5458284d08efb217c5ba87910e42104c3be899b0bfd1e563a8807d16ea1c843018413154a16fc454891911e61c9a3a8c475095d125616e84948dab071413b43d1895612940b48b7909220f444ef8b7110a2090424a8031038e01dc07d8387115915b642f8791010d11d65b886a1004e2de41e8849116ea2ddc1978b0509561294120847b08fa234c1bb88b513ae0e641d0893501f616fc23a8b750f3e1c844328ab50ada07142f88143061911d642885c910de1d4207fcb8317ee03fa013c02708ea12ba2f0c6d50bc1069e19781a68f2701e436e449f807a1c9a24ac5c50b9111d60138475093d02de24a80b68eff20fc1f440b7807602da3bec86513a216fc0a241a78742069a383c5f50ae1127e5b880270d422dd4588877d08f612b45bb832f0e0e217c1bb89d7074216fc3a4849e8efb2ddc197885102d221bc2e4879911a6008a3a8c79900451d3e2f88b968e9315a404189808e0f217c5bb88d706ee275c1d085bf07de1804318868a87df16fc46883ee89871bc459844a1927e073c4c2435786b60d5a24fc72114390fbe4a0871b0ab90f961c887510b6a24aa0ecc86503b10e060b48a48867328dc75d431b97f204740c240878dc62004043430f8722216c2db891885df16cc3c3876884cb2fe40c1426191ce18da0d6c6090699069e28889c8832f171411c823281df1e4431f865281db1c6c13585bd10be170a06fc2ef063502ee2888adc804f30ec01340878ff6301c3e4408593ca2ef2040cd2714de349202dc77d0efe2e1a029c0ed18e1009e03e86a116ee2dc411c80530f32077c5ba8027065e2dd44698b1103be1e6411c805b0e4a08ac437884900461c04025803101de1ac41a180df0c22190a02dca9308d1009e469802702b624540cb8a33034e0cbc0114027804e2dd40ee81df03ae1e6411c853310d21c1c02d833906d605044f38031019e0174068822b010202ec03f8c210109016e58882391526008c50583e507961c044f38329006208ac0d381310d6202ec03f80b10306098413283ef0942127c261838d1045014e5b88a930d42172439288d308d1009e5ba81dd03be08e401d838b0d6a0b1c1c086b100ba02040b38889010e08ac18781ad004e016c029470796ea21a442447038472056c63046e1854a128a36fcebb0d9f3b442f9433b86720cec62546b580760e2c06741179a4e045c69242a796ea1e6c15346b396ea)) (q (ReplayFast.packedGroup 6 0xf122f0c29d0e29158e3ce8562829f21840a7416196f22dd40b085e0836f17d44c04127836e00dc626411f823e049c4c04605938612822c8c2bf06ed15d644e898481633a6c058438f871e2dc2038c71f00e22c922b5c52d0a6e2e12127c24f123a1f4220dc5d90835149e5bb83a11625148e24888b889d321dc4a682b0852b124c14a844289a32c0426844dd855e1b2a268c6db15d90e4e1c98a7a8993234c26e41e7865a079a263c4c10d5110de4228436896f17c43e644ad848e20ba254c8770ff1127e58284d0846f08dc11940ef8da603ba07cc79f160a03e224cc69318161a3224ac13f139d11de0ba8541091110de4df843688d71e7c515443796862bf4316441d8b36103e7bc8467081d106e3228b86866b0cd45d043d18a162aba1d9ca011f1109f64f18bbc84cf04d422685fc8497106c7c4423f94761cda0d7c93b11910686501898a81f32bc461e8aec815f3abc34e86991d863b144a48ebb128628d440780879c060bca013c1af004e03e40d0808712c22d3425785b1186202bc54540b98732213a013c0b9004e14f45bb40fb94162a0a05cc08709722dc40d780f9186e09f45ba81af01f225844af85b116ee2d343d5802708ee2a1c5488a970a462de454d8087176e2a0c1578a09141602e416285bb0e4e2cdc0ad8239125614b401e82a1030606144ea89cd089204c452b88770e0e0e1c06740f9804e099c5ba402791a6021c25c846b12b20ecc5bb832f004d02be5a68a071412131a055ca350dbd009e1e883b3035e02bc2358027010e12dc0558b75086e2dc45bc8b7709322a6c5f98a0b0b5e0e1c07d81b5047e03e41258277100e107221bc0af16ea06bc1e88a9b08d610dc5f9441d8f222fcc5a68b2908d2281c50484c70c0a107441587f688d7234c0d783b307a211ac03e40af91a602ba23ec833106a2a0a057c3b3035e0f4423580ae88eb00ec1c580d088d725844af85b106790bb64b0895f0b620bb2057cb710766009c5bc8b7704820f4404384b907962dd425b84a900fa06bc5a68b29139610dc05784750f2206d411f824b04ee201c430846a88eb03ec05684f10e0511ae30387f6886f2ca4469879110c2181c4e8814f101a1f94348885a88632d3450843ef870e0e6458943d1810e12ba1d9c1af010e2dd41d98087095d0ece43d807d12c2257c2d888d308d22a6c5a6861b1412056c0cf8b71093e071a13ec7ab164e2cd20d7c1af04fa14f45bb427d96ea021c25781af04fa3f0c43d879716ee151c2ba82c31ef23c9c77f8b750c1a37946c182b50566373c6ee8df11c0e002c33d8e0f0fde0c842578f9909723abc0dd8b791ece119c1e884af14ca2dc40ad83b287a33a6c2f68a350d363aec76886350d5e302475b8ea3177a27946ec8c1509962c2a1d9c19f17fd06be04381af122a2dc21cdc2390b921e64470433d95ca2b7c54142ed95ca2b7c30d401980320bb217fc2df09290bb600b801b03c10b3e768863484fb021c13e82cf095e1aca167c08704fa009c5bc83cb16e22ddc29e815b0472172448a879903ba28cc105803111a60dac01142c391a631b213ec27d12be2584156427d84fa2dd213fc2bf004509f643d8797160a0d9403e425d96ea167c12e426788ee1a8443d807c84bb183458f42598a822dda109c89b1211079e169827e82a72ddc29e88630b9102c675785ed0df1021e05880870a7a2dda07bc04d0689033650580f6815b2ddc1c3839b0c85021e043896112be02c45728adf084a12b4056827d04b902c60588087015a25844af871b02a616fc5528a5906ba153c0f38905064902c60438961015a257c38d895916ee1eac51d885f058602c42568bcd06160c4461d8259169a234c5bc8c2303d602fc2de8a9b148a1dac5b886f104ce11241bf838d070e184c0e28225038e00f439340b1815a021c4b0895f0e360b0c0668477169a308c2de88d316e2217c3b58a45084a2b540f58a9715222a6c05f8b5d16f21eac05c8b77044a084c29687270ca200f447b81c703062cdc49580b1038a04c44bc89cd170a2dd443b838707650b0e5058be7126630c44b442a9870e213a13ec96107dd033675785ed1d36021c4b080ad12be1c6c4ac8eff1e4e3f0c42f8d95169a2d744698b791ece119c12e8f9903d6308c54d84c90b7a149c0a68b7119fa0334056808712c2257c5a688d304ba109456a81eb152e2a4413e40cd9a223bac23980cc84bb11ec12e427d815a2d3404387ab12be258442f8b750fca19444338689139a230212ec95f1476258442f82c307d6275c2df8aa5173a219a056c0ad0f2e2dd20a9c64f16e103de1e58baa815b02b407b853d16ed03de5b88b77010e02b4359833d11a6099c23d88510cc20f444ef8377016621bc5ba85330b8a275c13885bf0fba00bc0c8826a81cf0e2c50640ad96e2021c5bb89591dfe3c9c4af8a3b12c230dc7e18d83056a36546ce8b0b0946178c6f282b31bbe37c4425800b0ce6383c3f78321047217b413e8b791ece039c74d86b500760e2c327849b016a17d406888d3055a11a448188fd11f220f42eb837f017214b42a38575058e0b3c6118043141616f4775856b16ea373c32d852702a60d6c3068dd911320434056869f1a220aa2073c27d16e2021c5bb895912be28ec4b08fc31b060ad46ca8d9d19fa2c2c25185e31c1e03dc05c85410a5a151c7cc82ad11a6) (ReplayFast.packedGroup 6 0xf8c137889715b514061978333169a19f225dc5190a222bca237c5b5097511765a6874c872b2dd43cf857c8713282c2378b3e870b153c3e5438395f62c5c467422f80fa110a110c26d0df600dc0e3410782421a3c083826e843f183458f4213894a111c21f420f84da148414b8b7908862c044f9845d0c8908362b4808312f5079649f8985135e09ba0bdc50b0709048e3fc81230fe105ce2df8568828f1e5c4698b0316e2051c4e189bf137205ec0a38b0309a20e5444d89f30712226c36b8a1b041e07940b9820d0dae17c4326420d84de296c4a2858a82f7204440a820d160613445b8839511361b5c4f98a1b0442084c01e86d702f608e44428a7084272e1c529863e841b00f436b8239110a19320b9c20f03ca08840b983830b15051e58184d1072a226c36b89f314361f0c109850d03ca08340b9826f0be2051a106c89b16061b5c4f98a1b09a2087c2fa8b71045e1404106861116ed140611c865e845f2c0c117889b0dae27cc50d81e509a2087c2f8826f14b6083c5c3889b16061b5c4f98a1b03ca2514137439593e62d1c5918af6845f09a4117865c843f083c4c387cd043e08341ca44d189a2234c4af89610b9627cc54a8a8889a313443278b7089a31e5c54f895f12c22c0c2688b030b55134632a826b12821674109881112de1ae220bc74b0dce139445343c58f5627ea153c5c509e508f65ba8dcf0ba1088e11e855a8317059c524410d93e604320b0c86f10be08aa0aac1dd082d04464af84d0821b2c0c30140a185be0b740b086dc813302840aa81110a56235c0b483c9044612bc418883503162ddc16582d705ba0b7c74d863316e233f411c833302de1ec44ac8c37101a0d7477f8aa904ea1b745ba80990b8a0cdc11984f307ce091c12a85f7078a270204ccfc30aaa04346888681074202643b087dc821b18342f68eaf161619a4159800b106220d45548521021a05ac36f8ddf0ce637946f8884b0c8e1a7479384671ef2209c4198dcf1bb227941798a351d763b4431a82a71ece12346c183e7140a0d042a586a90b4a232c75186bb1d6e30242fc8f0b1e3e26ac4ed8f811f222e2c2078f6b097a3c6c7838eeb1de512362fb86cd0fae194a1e2c6f10fbd062e5bb80a1092205a40aa81110a560f242578831106620d416e82df0c6220345b887a304722dd462c832f0b8a090428184f307de08cc12382551382213c52b87df08861bc415086370fce29620b0c13b07a504462a08b76814302842a08b7681430f145bc88350cfa2ddc19780a0814f0b7c38640a196f2226c5498b751622028436889f70a7d0286418882716f22dd4588861502d205545b8853b1526226c0b0823907ba0f142578a590002234c1c88605121a190c1bc803d05be1ac444285c5014e18ac088823302621bf412382550306062c246818f0a0202821e2cb790a6a18cc5498ae506ba0f143688b748a772ddc1658b2c8a6b2de441888350a6a15544af882710660a9c52c453593e62de2153cb7516061b44153858487630ec429a42a78fae15f2111c53b16ea075c11181d503a620d4413883116ee1b742958b7916061bcc51d895f06f229641c782a716e217c459688d30c2d14ee29d854116ed14ee37a8b7082ab189c29d815503ae1bd45b844bb927624aa1e0cb7705ae12ea0aac62716ee0cbc4fe8b270a7620c441688330eee068452c86ed14f60f043fc86770cf217ec0aa839111a624aa313c9fd106a189a1e9c25f07a6105a0c6c1b3025e063231bc637075e2daa409c93b122d203e1508abe8f770f243dd480992fe17d406747f393ce17223f3c94110f11f2e4fe8a828f7b030405e89fd128d163e4f9858e8f731bc409f87f08f6f145c57543ab8b7e0eaa3d8c3ef16e11e7609781b3030d1e6e1ae8a248f2b057c4264787853e1e1a348c26b0b721ec2188c9d706220f1a164c2c91b4e0acc15a8d83178236a2302c38b0c09109e469842689bb2d3426e43938b621a4205fc0bf072507fe4dd81fe86772f6c19d455f9622157a309c4910c2518b616b862c8a4f28ec293447588ea2dc21f7c3ef16ed03361ee80cc8d6b1ad45b840b7859602da301caf318722bb219bc33703be1a9221bcaa1086d013e16c804e8343257c0d0437d92b6180a00dc38f06f9005e00d80170eb90076010801d0eb91e1e28b83468dfb2dc409886d70472017437e471591f23a6a383c5170a41106615088a90e29062620c870703111df616982d9123a0b4c49089e702791db654c870f08d11d664f986f88ea327cc59e473d96f227ac58187b8887f110c5dc843e870315041c0472f8b6209ac5838a590eb11c1e40e872e8c532474314410b821630a408484928a470f242a082d70a4508162de83c680b3018c02c82048d67282c4fe86b28e0b2d344c647038e2e254a37cca9315191b7e60a861f05a11b2e27785c88d67220c21c46af8a722dda14ac29504d90ee65bc826d050a0ee20ffc1ff1779109e1578a99084d0d7e78e84bc86af0d7c1ab469f82be1a7a0e8c8610fe507360e881cc80db10e4221806d014913a62488b6c856313a44a582b08d4337646f9884a8d3f12443824699857e1c52349ca9b15320622348c54f0e4d1a361ce8671853e2aaa322cbdf16f118b646b874c876f04c4121803d0e7a060a0ffcb0b0cd2367460a8ddb076e07fc5ba43df853a0f7c4ec46139536))))) (q (q (q (ReplayFast.packedGroup 6 0x240c4b08aba83b30b2c1bd41bd83b2191c0de8d83056a0acc6e78ddd0d420b4458541d9837a360c15a82b3001619cc6e78ddc837b06f41598669161506f60058dcf1bba19cc23186471c1e1a8458586690c3e06f441a8a3916e906f60de8b74837f0a9433441bd8f3e1adc04c83be836704fc3a241ab9bca18342d2418d8016377c3394185893606320a9cddf1be2212a090cde5001619ec339860d1ba23772076cbf7037a06fc61940738c2a2b945748adf186e25844af8a3b02a603b42d881b306ba2964039886f106e086c10b83930a9e16c428585d3156213cc54d8b71030a1bc40d581d880e72ddc29e81b306ba16ec0a9895f12c20e4c2a78a590b622564076861515b22b945748adf16ee28ec4328b330ba605a4121812107ba05a41388b7700e62952090c14d046607740ef86dd024106161ee824316ee00f41f783b7131e061419480770802090427a84ab078501ce28585c70422075c2e2882116ea220414e87e516e200f4039865707ce2de418f8534836706cc1e58b7902a6257c4b085b115ca2b7c1ee8a93151506ce0a9895f12c216c45728ae915be06cc54d8a8b0c2612440a48b7914322dd20d9caa516ee0bb41cf839907560e1413a815312be25842d880ed0a16185456c8ae515d22b7c61b8a3b10c20f140ad82430a7612bc3ca82dd05be1b7415385c50466091c0d984f509ee27045ba8a57091e1f7a0d9c329026205243a6881d0bce2dc40d98873041d14ee0a988d315ca25a2176c3ab070a054c4af89610b6203b430a8ad915d22b7c5bb8c371476175c17687950a76076c12683c50486295229dcb7704ea1b741e282430c860e3c5ba886111a6142c3f2861716e21a7c1e042ed82a60bb21e0c33707cd0eae29e8b76870b2b7c0a98ae511a61d4c04c8aa486f3063c1e140ed82a62b645748adf12c2257c1bc835d16ea1ca41c286af0a9e14ec5bb886101da0f045b887651692105a1bccb7516e2258456f8ae915b2054c4af853b0b620de45bb87650755123e3788636875721941d5437990c20f14376848f017d054e0a98ae515be25844af88d30ac9054e2ae815b16ee14f40a982ff16e1054e2ae815315ca2dd43188b770a7a0de43ca46318c26124437e45738526105a1bcc53d06f115760a9896112be16fc156855c86f305a43658b7082a7054c5728adf12c2257c2a78564824b04ec09241538c620d7456c8ae9186e25844af8a3b16ee14f4434864d02a60e741f541538b7605a45bb853d0c9a02cc5b8815306f2136c1c785731282185c29588668c9b05a429e82ff16e118c63188b7707022dc2318cae515be25844af854f0ac918565728adf12c2257c2e588ec8b9b25bc4b985cc8a933abc75b88c48a7f11ec23444e7865e139a069c9c301a5039e0738b768a7714fc5a6853b11a627d229dc53f0c62068429d453f813214fa2a1c8eb041914fe0d08c0b0c62296438d83aa8a2b125c0c3448f8f6a1fe2243c9c307f50f4e0b283d2885f1454247430d94b210ba0bdc32f02f509fe2fa8abb16e908a65bc8b0313d61cf41378c270a9105c63c888390a7d05466d38da9002e1e2445940cf8fa61282022c2cb113611c42438a7514da29f42a18b7516221854121804516e218541218b7516220b2c238848708f6120416f8a7514da29fc53e8543169a08a426a822b0f3221bc0a380cf16ea24d449d85430486135431f822b10de08a43cc8a7d01ba09e42f8830d0c9a04c440e84e50a322c9c56887330ee6008a067c3910aa2157c0b88a5f02a21f1c1e1876f15a204ec13f4045902224444e18b71076e00f41948b4d16e2121c1658229019e011436e814709d11dce03382be8c2b2dd4165889b08e2121c5368a7d0a862d340a38773169a121c2a18b7116ea2c442e487990c2a202c1c84773902224444e18b71047200f444285c9131e1e640988a708e9b061c5b8470d8a32142c57744f38d5e0f7427946fd8da22de2090c5bf06ee02cc26d88b502420e4237ac38f129d1b9e159866916151b7e4eb837e826f04dc226843c827b247409e825e8d731de46088a148a8b037c2a282b8875f1ba41d746b19e2626b478a469b92b211aa34bc6ef0ee502262a78088849f062c127468f87420cb41f5467796322be232fc0a300f919760498d108cab05a426a461f9b2a187c232463d9b9e1a82317cb77071e208a315c5c106260f1a255c4a509562e122a5c9c50a95189e2cb890a8c231bc442f8766894702942214015802a2de218cc6970d361b1475d429984be0c6414c44959616128a019c89d006503d61fe8405030d024e07a809301e511e65bb86dd06ed025e04b80a3069d0fde1fb82e488cb367460a4441930a270c40443b5969a27f43174245848a09445c2417f82fe2dda154c38d0551089e24a843d0de22882109c517079210a4589839f109e084c24a82d70b7e275c46b85f70792089c432892712f22882113c9d705ae0b7c16e88d70bee0f2448e8927054210fc23c8979044e0ed2109c39f109e275c46b85f70a2e0f245c28213094a203c220893d0de204fc23281cb10d21dba2fbc7210701174641c877e8b6b034402e8070851f13e414784fc8b4b37c4703457d8dc618f2031ceaf0bda2dea02bc05700c60d2a2adcda71b521e143c58b868a7f214c41b453b969a16c41c2453596f22c04322450d8f562aa21f1cb7913d2) (q (ReplayFast.packedGroup 6 0x29ca1a4c79d01d50d0e1a1827e862317b4367410d8f3e043207bc0f712410c0e01e805c85ab200c2284283803a11ca13fc5eb12b62602133c9fd169a27d43de879a840f081c13b423d964e105a114cd9d099504365a6810c844f234c22e421792b2127a109c267052905de75181768367145c0d941df968a07265a68073114105de1bd83b082cb2fb423b414b96ee14e4059412d889e106a06ec0cb01ba03941144119825a12da08aca0b0e4a120c54140eb95360ef2063c55500e62bda062c4910f3900e606285bf03be05dc447807316e22dd427b84f509c627bc05081a10a160cbc46883dd0d5e031c35286610f3e21941f78165039203ac1c78b13073e0454304863b0bea06dc4ca81190542227c1a4821706b609ec3ea826d06ae210401c810f08fd04664978721126a0e4408c814b0edd04560ef817716e2031c06286af09c6198419781a116ea01cc447886513de16fc0b281c901d60e3c589879f0d4a13dc46883dd093208f419783ef10ca2dd43cf86a50b7e142c46883dd0d5e0a8444f8217124617dc2798213044e1f5408a8841092508f6188864b125e2b5c1c887c9047209ec3ad849304da0a5c21f4217872209bc5598003060503ae468827f00f218ec30489230722243c49880eb0bf1072635781df065e05dc4f78073111e03142df80c716e2138c330886502ca1a940508b750a1623441ee86f504fe01e431d860912460e44487892d0542227c1378003039105963a486f5127d031e06285bf02ee223c0398b7109c627bc19786af000205942e48865018e1d2400d893e818f05dc27186af16e200040b285c910ca16fc46880a1018e0b7c36e83d30e4208f2063c4df0e42275c0a240c583be05dc447807316e2138c4f780a1065e234435780010742121c49f8985042e1abc24383a1111e01cc5ba850b065e23441ee80c515ae264c0638ac30542227c20c87610c12198442f8923072209bc48780030b6e072210bc2170832133a10bcb7516e21abc27189ef090e01cc49f8c670bea085c330879f130a0e84285832f10be1f241c884df05be0f4c37883db0c1226541a285bf158d072608084930d821da20bbc50b065e0f74357800102ee0b7c153417b907e20e4262417783921abc0bd87990142142c19788d107ba00040bb82a716ea0a0c35780b2850716fc43484db13f2249c2c481910f5e2b24434874916e20e44371823908061da43c082d483930f7414140a183420cbc46883dd01820314050842709ba2b8456f86af16e20722050c6af0a560b7c1ee850b065e000415386af0a5612441ee84af02de142c290832f09c602845b886a502bd17e644f826e8be700f427441df8c9e2dc20bbc1df02ed178e248881c89c3142c33843ab859e12cc1d544df89be13841bb45d985da187c6c143bf9b2a0efa1d8c6cf076212ce3628eb688ef0f3428d42d785ae12cc23b45d38a220cbc1a545c78a462dda1a8c351036d15761578968835b1a543e281ac8a7f235c381453b969a2d1227dc3910c4e1772176c2ed182a178c53b8494877314941dc42e982620ba437f44f38bea01e2273c75d17d9132e0dd8c148957026c490448f83762fb2079c25b013a03ca246c6fb06a60d6452b431b9346016c18d43118b7e0c421edc85f0fe109f65f8827c854b0a9460a85e314ee1b821dfc1bf1b3a178c30f8d830dc1076617f831f0ce606ac0ec416b837e05aa1d8ced30be50ebe76985f887573b4c31a43859da217e21bdca371d790c6651a831885930b246ee43218592377a005c2c900150ace1598ddc863f0acc6ef42ff8566002a179ca051bb50bb658584ca85a32c2c33442a5854a132a110c7a70919057e0ad82208143057c05042b78cfe16fc3408144850714f4273413d93ce04f2063c0c70fcd098e52c8690848f2f5417f42438d1e2dda11ec13b0c21056612b83b082ab0f6c0aa4111818a044205fc7ad017d04960ac81248437235c29f4217866227720dec35d18ad054e5a6880d078904862a38b7681c72d343a8404781c6344415286690566011c6f2812102a6038c68882a50cd20acc0238121037a1e5c385883b0c9e08443828a99169a0ebc27d8a58837b383c15b87ef0356373c6ee415385a2054c190823d05e502de51d80e6808f011c05b864f097d02de05b864f031b234c4b440b781c63444152866905660b446ef818d1c1e0adc3f78dcf0d4101c611c8654808f011c10884bf07022dda023c047037a234c07185bf13e62de461f8d11054a19a415982d1016a085c11c818d06421fbc707879f0e422034382883916ee0e2c35a85f500e224b44fc89190542275c4ea89cd0c9e15fc23487b711fa240c54882cd0bb21b7c51d897c80e30e2c24d823900761c5449e8a8702d202dc14285b4808f2ddc4f98b791416038c68882a50cd20acc1c5803b0472126c02380e30422383c4fe8a0b1a220a9433482b30c46187c0c68ddf056e1fbc6e786a0808f0b440c6821706421fbc70784750d6a01741318285050601c411289e7008e208a10bcd11054a19a415982d11bbe373c3504211901a28e20eec6e71c1e06346ef82b70fde373c35041d98fde0ada071c0e30c9e12fa071c0e305a22c2a071c0e31c1e360c15a82b3031a377c15b87ef1b9e1a82071c23916ee0e2c35a84750bea038c2df81d90e422d34469861b150e0c14406878d11fa) (ReplayFast.packedGroup 6 0x2ddc16e8242803f01245bb8b79003e067c1ef8b710a8214ac16f8b58803f028400f8507080620ec3cf8b4d01fa0abc1ae82210aa9007e0508fc300922ddc2a08f270c1a37943cf8b791ece05d477f8d8309220ad416b82ff1d5e19ec5b8891f018a08e474d80190bda2e0c0cf8f79095e119c5a688611b9e0acc0d586470d3a007c5bb804916f2124416b854116e2247c0cf879f02ea2d344308403095e03144698099074216fc4c6872100c628ec4af85271386024c2df89230f921824344824a8127024c4098b490d120abc13581970f51024e129828304f2024c331819d18c5018e0248b7702ea2de40cf8099169a1e7c0508b71092226342df83a104a6100c4698a25075a1e341a6803d044e024a00fcd11054a37646f6808716120b3c35488cb19fa007c07983cd1d46018c07789ab136a12f478d8f071dd63bca00fcd271a4a007c16241978f6a2e4a050c04916ee1504582879f16f205d419780a1032e20ec5b8891f07de10dc28588d3153201ec2d585a307220e3c00d89b9102210a4321859d05ba0b7c1cf840310c21714153826b0a0613dc3668237072a0a244238876832f2ddc197804916f215040ba849104c20b7416f85c50a062dc41f780c50482065c25681b9030e072409586dd0a160f02130c0490d5e2de42954237895a08da12dca990b56168a053cb770742029c2c8424b8ec20f1a113c19d0b0d087e43680ab9d363abc2f680aa83ef2ddc02782bf0eed07c656887e483bf09b414b84a283a31d8449741bd8276154a0d0c7c908e5067e5a681de82bb3a8c03141398af62c7a077ceff0db203bc78541259dfe1aac7858eeb02ed03ce178848e81df0e1425983ae80b71564358805a81cb27c43ce40db8e422a1a051c21f0161027e00c834117022e0c30c86fb0f3a24ec38f8a9b058102367c5824b09a624ec4098b37139a287c51184a880b7016c3c1407b9076032c07280ee80eb3abc19c8310809301d4024807b16ee2dc40278b4d073a1e7c4fe8b05097602345d6807a811b2de4469861b034227d43de82670b6204e41398299076101ee5b8804900ea06cc5bc813f0972145c14f843b0c461e7c5a68b77073a013c02c841f01361c040e84059865e0ccc3794049969a077c024871710762d340a986f6809301245bc805912be25842d8822680b32ddc5b8804916f201d43b280e2809301245b88b0500ea145c3cf8403014608e40798059013602540f881f702ae049403d8a0b07cd01ee4af85b1169a031c54587ed1536036c03d4059969a2dc420180490146257c2d88239147601d428b809f068a196c14e88d300b20abc0ad82710692078409e891d011901663cf8b4d16e2100c02480a312be16c411c8b0500ea145c09f80c715161fb454d80db049a056c48e835b00b2078203dc07b04bd03ce5a68b710806028c4af85b1047221845bb80750b7e275c1cf8399108e03cc5058a09101a054c383854f0726056c0b8883f125600f41a481e107d21c7c02e828d071a295a079cb4d080616c430d40db84e20574018826106b9028e051840310c22dc45bb8b0500ea16fc3cf8b4d1412281c406854f0b6220dc0b88765107e1f84235868b139a10ac5488a86814701d45a68a2516ee1d945b8407b91a600044a3404996ee0e8403a809d04b62dc428b813f169a100c03d8a3b12be178432d809f0b6208e40ad801911a60d6c19f826d01e6012402c407b88062ddc5b883a100ea096c28b813f0b7e2d3406d870702b608e43b28a25075a03f4406854f04e21ca4192835b007a0f9c19f871f01ae024c0cd807b124a04f2024c049123901d603a8b4d03bd01d60cf80a3160a1e7c5a68b7107a22c1438b883b0f3e2d3403a815316ee18cc29f8aa908320e741bb8745075206f21e8cb79152a27cc268814715da07a45bb437b8e4210520cfcb4d03be067a162c6ad05070f9c28c83d0833f2dc40518b77009e218411c815b053e12e42df879f160a100c1ed8b7911a6067c1418a0b140e2034157878d0d9205bc2d88b49007a1c7c0dc81b5058a0dec28c851307a2298402e43d182de08e40ad80190926122c1e180050de23152162c333057e21fc09d87448507234c2018b4d144a257c2d88a8283a327cc5a68a2512be25842d88226833f028c5bb839d160a0a7c25c8b4d065e01cc1e5850b07a210b44458345014a154c30480030de2234c43081d10ef62b5c58c8b230ffe18fc3af858b0999028e5a681df169a028c41d871702a61bda0c9cded05e60a0c5f840a388062ddc5b885bf169a056c11c83db16f2234c05187210ea607ac2ae8153141620340758a910b2600f447b871f00ba2cdc495819f03260e341c382a113aa273421c851313fd028e2df83db11a62dc40ad823916f200642018b0510c21e7c5a684930836282c5048a07101a0abc2d88b4906b6122c1f380050a3221fc31f8a3b0ff21fdc37886090786009c162892b01462e2220dc8d3169a1d4a20cc32f0666269a201c96118bd0d365bb83a111a6056c11c8019160a21843cf8b4d09261c841ad848b07ce001414b851910fe28ec1ae8b490c7e1fe43fb86f10c120f0c1a680a3004d0f6e5a682c287a72d5c62643bd9d4a3adc4624185847200ec0c242998c120a621d8c35d0dd50e2614b844b08750dee34683e686b71e7454d8389116205ba064c0c9019629ca070c0e101ca))) (q (q (ReplayFast.packedGroup 6 0x165418080f2801b00341f64125918634446c182a50341024e0628d8304963de400f82ff02422ddc48a886f02b6230c6888f27187e2d045a388d70f2e08e47078b0510f6024c17f88d70496031443d8eff0bda18346f2801f0242230c68881bf03ee383c74d84631d5e1a746c182a5063e06ac3f78b09059e3c9c11c815b013e1aa477580ab10ea26ac2ca80f313523c1c77980a103420212049cb791526011444d81271f32078c1998aef1dd633f46e78f651dfe17b43068de5037e07dc74d84631d5e1a74152831f03561fbc58482cf0156084c4658b791bb2021409283b3183a024c1a082f102a1078e5bc8c3f173e1b445498535160a24a45bb81210f2e008c568835d0fca13942dd86171022006c2cb84d9125d06866e78dd881e73de423386bb16ee048462282531f223e640cf80450a8a3d9c079819c82bb2a4c3e087e30f8e157a062c0c5090212fa062c24b1532007c17f812116ee24544378c3f16822d1c46b8797160a05741258eeb02222de454c896112be172c10d816f05fe2b443068de5003e04844618d11037e07dc7078e9b08c63abc2f6869d098204445bc84671ece21ec77f82d7160a3de448a886f1e4e1e5c6e78307056633f435481ab11961fbc35d80ab10ea26ac52182531f223e640cf8545033a166c2078f6b13523c1c77980a1010a37640d080c482bb2bbc011836d040600f44088935098a0e5c2d5894502b900361f883f305c607b4170800d03c509867bc826084072c1411c888513020b5c5828a990f2e16ac2f78a51072209bc408858d04061ce4324424b803e048448a815b187e08e401d82a304960d245bc81990e3d092e17f887b1dfe007c7078121118634440df8dcf056606ac3f78eaf0546360c1528dd9010a0ce40238283054e193c7cc8f791e4e08e40ad8eeb00ea084c125801f047200ec582812102b6172448a8c3f05d200ec11c815b1672082c38f840906f1092e5bc8f670032055423388cb1706092a1a4cb0506920ba2151c01f02422ddc1c582cd0076056c2e48239069a0a8c624434d803e08e45bb838b0076221458281210c9e0b340ad85c9187e1e5c1a68333057e1c3403283b70f2e2c143a088d70dae29c43988a88876f2de40aa849b0a4221c4136805c869b0bfc3cb8b05003e2ddc0908239071600ec44285ef10f63bfc0238e0f118634440df8dcf056606ac3f782830c9e3e647bc891510de3c9c46b802309a22de47b3815508ce33f444c8473018a0d32130cb791ece119c130409993a20262063cb050f2e2c9c06343a3874614dc21741259d5e3a6c58480a1024905463068de51bb2021403a88751356290c35f82530392054406f8bed033a2c7c2d08ea50a922efc7c943b19ed63e44207819f0b3606742a2439585fe27f45828a9916de2c9c276835d0aaa234c2ce8395168e2d0440882b114a10ebe4b085cb0bc90eae16c82be87531c64389835c873f3e641294395953217321c2c35d0b3a20442c485cd14a106f619982bf10fe06f21b4cb0501ce0cac2a38418869b3bac6e784c10699099e5908008824b3a8c09280ef04cd0d6e2c08a50869b37643548085119601d412542c1826a117c1e142419d363bfc0508ea305820eac077821304810cfe0ce82b885ff007c19f815b16ee13bc17f434987f20fd437f43298b7e0ab4434869685d30ba4194433f867e14f45bb41cf9e263c5407f89b712d609ec3ce8a9b039d0cfe469801f0472056c039879716ee0cbc5198022863700ec11c815b16721c7c105840106f1068e78381a31dfd08f6237857307c906be0d7823c86233e642d043079e2a14c44b685ee85ff14f42e442f390ee1fd216ec5830ca60fa43a1881085af234c45242c590022e8a160c5ed07090a9e2f682ce85332de424d83b884830c1c12041bb83761192064cf0701922f92062c1bb0189076e0ed879284a71afc129424b8d7621d40e489ab1486092a146c19d01bd0a0e75785ed0d39090635d89ab0392290c15c8f910481099e46589ab04c31aec52182538392092e7c880df048316840ce42378d8e3e3a113c5a91f0508864ed86bc84333c3479042139e161aaa103cf0b1e4107de17f867a8017002c33d41d1801619ca0e4cfc30d85067e7e184d6833b3f0c3324197871e151c321408d8e9602320c2c99f063505560ad818481d7124407541478e1e23b2088ca95028d01ee03d8b748187058c0aa40c18182044205fc0c3017d05ee17682f2829f18ac1e1401f803e053c43d41098212081a0a7c14f0eca2dda0a7cb770a7a2ddc197801f11a6053c317817a829f007c4e888610f220df40a7843116521ca431985bb0bfe1f3c1dd417b8f22053c1be8b4d0862272c10b86330b5a165c46d878c82bb234c0ae826e82eb16ac372416b8972084a0aec391102903ce7b5841c818b05ac60a40a78fa621f2050ce9b02b90266409885a8127349c10c8d2480931b6c00a401f969a007c02483c916f22ddc2a085bf07ba100c4308b7107c207dc327823901321e7c5818a0b02ea0f54579841912be024c024801f14160f245bc8b0316ee10642a089d709020dda049c093104a05ec0508b770742029c23c88d70ec60742050c68b0c121f6c3f4858512821c9c4978761014200f42368369076e22142b840a18852270c15540938092007c3cf83d512be100c04c85b10789007e5ae801e80c7) (ReplayFast.packedGroup 6 0x24617f8b05004a269c4af808510f600345bb839d053e1d1409d804f057e2aac291823902b605ac048409f96f227cc33e8a3b12c2226c5498015160e2a3412c877681272a642e58a8a810b00340128797160a2aa45bb887f02b608e4503852301223bac17f887b001a12e40128797160a2aa4505816f003e14645bb887f1476039c74d85231f323c9c2c78f67140e119c77f8f791c1e2e0c1d78d8301420ad40ec831f03561fbc18c84c10d52232c35d81c9057206742d08f91148626ac43a8177010a373c6ec4091875e0062046ca57008f125c18e4025801a0bfc43d829f160a12e43cb801f0472056c0908c3f16ee013c1ce8369122a17244378025003e0bfc0908c3f10f600345bb891504aa056c11a85c9009e2c1425c8797008e14143868a3b133a208c1c683870552295c256849705f618e2023cb77073a0a7c3a2813b057e03dc1bb402596f21914088889b1526049c0128b7915262c144948b77187e1e5c28c870d0fca28ec0cb88d30f8621f2012c02508be029415f80690379009600f815b02422ddc2e48915187e08e428f843b00d2063c15f8c51032e234c5fc400d85fe1e5c00f800d004a27f44698b05018e2dbc5bb8121147624541bb886f035d009617f887b01722de400f815b004a011c11c88d3013e18346f28d83056a07dc7078e9b08c63abc2f6869d08ce3d9c0498eff1ef200345bb8f2701223e6477584c10d52232c35d81c9057206742d08f91148626ac43a80ab0fde02340d5404785fe011c00f8e0f004a360c15a80b916f2373c15981ab0fde0a0c0ad887b047200640aa8b8308ce3d9c0498eff1ef23c9c3278f991dd6130435488cb0d76072415c819d0b423e4452189ab10ea01d40428dd9014102e604982ff0f2e27cc33e80c112c2234c5498ab081270bfc43d8eff004a360c15a800d003e08e40ad8e0f0242230c5bb8f271dd634441528429063e07641c588d303561fbc14180ab0982084c049801f001a00940908b770852056c48a88d3071e30fc582823911362a4c5fc819907a5024e5bc8f670a56027c4658f9910ea26ac130408d856a373c159402596ee0bfc046800d004a2de425f80918a8214aa046c00d024210a41c5811116f214ac25f400d811a00344fe80c6811f02d4163408d801a235c17f8797011a12140478b7913e619f406089610ac9023e0468f27003e023c2f68e9b08ce0bfc43d84851f323de400688d71d5e18346f28e0f0122360c15a81f708c61a740498f6701420c7c0d587ef161209040428dcf1bb102866c182ec812727cc3354091811a121425f408f96ee0bfc43d8b05011a121400688d70f2e14b429b837506e6023c006808d04720dc401d8885160a121446b87970e821c3c543408f816a0b1c139808f14162bb44af8564811f08e401d815b0e3e06e424d8b9b167200640aa82ff011e14642828bcf0b1e295c5da84930532057c246840d0121023e1f38355011e0d2a048c327057902365bb800d11ae0bfc3cb8b05011a282c2408aed12c2257c2b2408d960a023400688d70f2e08e40ad8091012602442f6801f1c1e230c68881bf011a360c15281d9063e06ac3f782831d5e3a6c58482cf1e4e0bfc43d8eff1ef2003446b87970472056c04f84670d52049404280a11d4603bc4d585950d763bac7798f07135231147c8819f057206742cd840f1ed63d9c4f9867d01822a4c4b08ab081272de449489f31526226c55485351122049c160820f04f2185c1c889c306062042048cb05003e023448a815b046a172411c803b059a02441c5803b04aa08e40ad849b016a0c6c105871f04460afc0c7864301720f0a048cb7913e60ba2046c00d05fe1e5c54c8b0501220bfc0468a99003e2454437800d11ae051c5048385160a1e5c2d582691532235c33b802315e20db45918203007a20441cb83910da60b72048c8d71416120454283a915d9023616584be804b134433e400d91ae0bfc3cb801f0472056c7078121168e2d0461f88c316ee344448a85c910de09540068b270aa21d2c04880690126009400f809102422ddc0ad85c9122a21bc00680690f2e15443a588d7059a0afc42a85d6804b023420b84e510aa3bac5828b6f1476190c0cb838d0c2e073c0ae8f671b9e0092049c797164e235c04987970e9615445bb88d7059a0afc42a85d681270b5c20b409185fe1e5c00f812111862ddc48a886f001a15443a58b271a22056c61f8b41168e235c11c8e0f0122007c17f812116ee24544378797001a15444618b27187e2d045a388d70472056c01d82cb0716024c17f8b77071600ec0908b41168e08e4582888516de0d6c51d829a81272c144428b6f1476175c4eb85810ae20e6c098814916721bfc1ae849d0b7605b4234892b01d2041a048c23d011a105c2728eeb160a0b5c5b78a3b03c6006c04f815d1ece373c012c0991dfe29cc757860d1bca06fc0fb8e9b08c61a7426086a91e4e232c16b8d83054a0c7c0d587ef015621d44d58221160a2dbc4b08b371156376404280a11de6068c4d48f6b044e00940cf80df033a16847cc8a6d12160404194400d803e0bfc090815b0b92092c0498091090201a400682ff003e0484793824b018a21ec77f85ed0c1a37944618d11037e07dc7078e9b08c63abc34e8d83054a0c7c0d587ef16120b3c0ad88d70472027c3548125010a028475180ef1356)) (q (ReplayFast.packedGroup 6 0x5440c989b90102156c4658ac50b3e097428d80c9012202c44d5820a805f064401782ac81132ca40c7808882632de4549800d16ee27cc2df886911a611a4547814d008a0744214406596f22a4c58188d304722ddc1c582210e1e1c9439187bf085214a40988065111a09cc16342218c9e11a20bac00d10d2193c11c8b77071600ec44288d308d22d2c39d80b508520b3415f85d713ae22d43ee81a502ea11d210dc86516a5084e2df89f908ae150c0a24211815602920e4cb0517de16fc3cf814516a61d24319882706ba05240e4420f96ba083c3928a48841f27cc5ae80710aed029626380a4841b1b8c3ba84fe8417290c78386670d7e0212101c211169a1c0a0fbc8690b7e136c3a4814483eb26ac0f6cf7916f23d9c23381ec81331d3c04c41ed94860e7a0f1c79f169a1adc4068c5883c32c143cb880314c6255443587f483b701cc582874f07220c3c48c85b70b7a085c1a1826b0ace006a0cfc5f1134a25ea051c0a30c1626a20b9c5bf10d21e5c4018173010617ec3f286251646067a0e9c62f042d07464e185bf11362c140248a3b12be25841f581cf13ae235410684fa8093270c44d8b050f6612842f58048839f1b6c00a826a8393050c04187cc80932354024894081470d7c0518666837b0a1414b822e83772ab413641a1919621d44d5815b9ef2119c0ad419f96321a8a0bac5bf10d21ff40a2863f0bf605cc353414f8e1e3c4c78a819f136e26c436082db09fd01ee03d817481933bac0bb851b1dd621d410380c90a6104ee07981a10e6204ea0a3c9ed0529039600f8d95137a039200ec147029e0074489847281cb039445b8bba8373064c4898bba82eb1ae40ba41b584fa146a0d9c869110d06be1c885dd102216dc4e341a3892a09f20d0c72b10de1e3a0cfc44f0afa25da0cdcbfd0b3d06662f68be4832734441528192831f1e944b38aee830f05bc0e8417b864207420b7c16f064105b60b6832082d71c84520416590ea081c7898f1506823c1c4db868702ca2f9209ccac500e9029646580a481c32c141ae8b6e81232f940488ec501c204e20adca430442056a0aecac517d104162ad89b302090246757809082b7055c0af833e814b21d435d89ab02ae290c0af828c810b0d7c44980a502d60c8c042817a82ab21bc43287d081131c7404482ac814b05740b5815501be056c7c680a5046d05ee0aa815b01bd05e625a8251074505be16881bb003d05b61df81bf045105ae7c9831082bf3e44188415d9eda3df20adcf990961055e7cc81c882ab3e6428441518982084a0a7c17b0841051e5f88420827f0cbc0ed413b858a2dd209ac48f0a95049e0e98c0e824b274c133411b958a007c40f41099b4e36a417b856080332c143cb8018820f25846024103838609da050c2d5014209ba080c29f073a1eda07bcb4d06f503ce469825a81df16f42e740e993ce00b201ac05b0bd221643b7402b806a00aa073cb77073a2dca072c17b1bd9037616882ed063e373c35040c58e3a1042060cb79173e1b441ae40bf91c623ec23440a78206029a05cc797164e0a4c2a840a588ce3d92015c02b0e3d02863c48bdc813f2c1c3b64095855a1c22049cac502ed004609e80110f6d02461de8ef2811b16fc3b340859f1a3c4c78a8341136e1a1202ec8d30c2d013e5bc8f6708ce0ec2012cb230ca1007e16885d880332ca4046400d801a007c5bb8019004a0e045bc89f311a61be200cc01916ed011e1568b4e803300644fe8025018d006600681b3009e003400f824d0472056c11881d503a6292400c80850122282c02382bf06de00c402e4091803e08e4006824d0032021404a88d3009e145c0ad823103aa292429b852d07021e5c0128c57147625844af8857008e1d54018871f03720d5455b834b0542275c3ee408d92b22bc2042c1b50211011e28b813f0fbe025429b852d06aa2adc1a582a1053a275c1cc8373027a213c0a7874680332c140068517003e093411c815b04620e04012801911a6013c0068517027e007c126823902b608c40ea8a490a6e14b41c08797004a315c51d896112be215c042875500621c7c37d848d052e0e2458d819b06e6046a00cca0b140e1c1c37d8019008e179200cc0190e3e124c01888811239021607283e6809f0bfc43d40478e621cb454085ca804b007c006824d02422452006c2ff003e1e5c0068025164e011c5bc8b030b1e2dbc0908b77147607d439b8915073a065c46b886f01ba2a4c3a587c107c5011e01289fd018e0bfc0128b27001a1e5c00f823902b604845a38b4116ee0e7448a85c9046a0cac43782550aa21d2c582887b072a2dbc51d8961032e208c469838d070e12e415480470d1a14142568a570512125c38f8639030e00f42a6813112160c5c535889512e625ac4b88461017e09bc0bc880510ee0bf415d86790c81011e1c3838d04aa21bc1ce804f0f2e08e40ad84b9053e0aa40238609009a28fc3dc8755100e11140ab850503c202342564047853e09540ad865b068a123428284ad092e1e7418e815e804b003417f8025013e003417f887b010a1d1409a813b053e2ddc027839d0a460afc5558047141612fc1f34047801a0bfc43d80850e8a04ec5bb804f057e007c14f839d068a2aac1a78523026a0094582823902b6269c4b0895f01221d5402685c9046214b40c7809309160d641a980470959) (ReplayFast.packedGroup 6 0x3ac469879716ee0fac00d847b07861134032896112be0d74397839314b22ab401e80f702e2124c2c3883f04f21e2c27d842b14d21552032c00d0b7e2ad43908aa30a762c143cb8c5903c6317c43f8a69155a03f40ef827909f5016622c818d01b603ec6c18a0702a62a4454b8495003a20e401a88770c8e1754215869d147625840528393015623dc0438b3703260a846f28b1b0a2e14bc09686c080931664198808e808b1e5c3068eaf04722ddc0068d951c1e17b4022870f0e4a1c8c38e8d8309aa3794775801f009e21ec58280e106ba0c840ee863d1dfe0d947bc869d0fde3c9c024833100b2119c04780ab02a2373c74d8eaf103e059456289ab0a3616545f286bb1e0e055c06f819d02be31144d480a306822e0427340599e4e1e5c00680450e3a1c8c1ae8b05119e2c8c7078d95003e0c84392863d0fde17b475781dd0d3a03847bc836510f63bfc33b870f1b06013c775823909aa3794469860d16f23d9446e806513e62a4c44d86f31d3602ac0678b4102a226e4465855b17762b1428d80c917ca26ac7838a430d7e021433380b1163e373c5f640499e4e383c0068d95003e0c84022872500ea18f43f785ed1d5e077434e87230e3a03847bc835d0f2e2c141b2887b1dfe3bac5bb823902c20e84115825712361c3c46985af015a175c011838d071e11540558a0b134e29ac02480591ece0294076808b01fd023e1c5808f0851022e619812f0a29016644d83f907ea0992022c07511a617b470787970c1a0034757823916ee3654775887b160a3bfc793808b1bca007c190804503ba06ac234869d0fde2a4454b8a9316f23d9c02c833316de233c7bc8b2308ce00d46e780a5103e04e202cc8d3008a11a45498b7908ce234c006804508d22a4c7b38f2710f63bfc2f68eaf00ea007c0ee869d1dd6383c5bb82390116365419081ab0fde0e842eb80ab1d361db46c1804f16f22a5c5488de50c1a01645a38035014a3de4520405982a2232c75787cb02b63de44d580a5040e3c4c78a83411e0e26dc34381b517c900d601a8c110169013e6ca8494808b00346ca801f064218345bb823900ea21ec0458de500163c9c1d08eff160a3bac46985ed1c1e3abc0b48b2b0f1e247c0b0891b04ae3a6c231869d01de0ccc1988b6f1ef218f43f780ab02a20164536804f0bda011423884810209013e21485a70c420e3422a804909220f2424484a5186621d44d585950d76013c5bb800d0a66226c088811d0281013e7b38a431b9e048c027405980ea21ec48f8eeb1c1e00346ca801f064205a431e87ef01562c145bb8239011603bc1998b6f06621e5c0b08e9b1656379479383a11dfe234c2f6860d083201641ea8a6916f203ac08284890c4204ec013889d023a1282091c81f02b901265bc88dd009104765fc811d038d04165bc84671ef23abc6ca800b1c1e118c34e81511ece232c35d816902c211ec36e812b00ce373c4f083c3103e25dc56288750a3626ac5f28a431e0e26a402740ef8f2e003411c8b7702d205843c782571236247c1d088d30b5e0fac1c7804508f612045bc8023055225844af8089018204145368ad101de1bc437783c2820b120423d800d018e0f0c3788a2081df048c0d740c193fa0abc26183c28117257412781f904860cb40458a78816b00d402d86e30ed616dc298409184e216f4192845b0be60afa044c0ef029901d65bb808901221c3c3df8075071602d4214407590f63bfc2f68eaf1a2206fc707800d077e08e4048872509aa076434e8eeb1b2a05b40d587ef0c1a1c3c6c18de50dc233f40dc8ac500ea05443cb8b050e462a941ae88cf16463c9c0708f7906ca02242338e9b0a362f947838219135616540f686bb0de6055c5a080df033a057c62280a313523c4c78a86b1170226c4082819a816b08e401d80b518920b1a048c089001a365468883bf02f605b42df8aa510d2234c2f68e0f0f2e3abc5a58a41029a3de423381751d36118c34e887b1dfe3bac5828cfd1e4e0304214809116ee0e3c00685bf029a27cc1078b7f02820aac56884e481233d9c0488b77001a022443480c108520e3c0ba85bf029a2a94469879702d20e0424883c9091204d461f8a6902620d7456a87e509f504c6006802516ee0e3c58288690b7e05345a588d30f2e19dc302889d004e09a40984135801a2ddc4348b05085216fc0a688d30f2e04d451d83eb13ae22d410984e515a22a3a09ac38f10d216fc0a68b4b11a6233c33b89a716462d045368605113a009c098c17d0e721322060c00d16ee022443d8869160a3c9c67e8eeb1dfe17b47578d951a220efc0bd8e0f02ea3a6c231869d1482119c7bc85bf029a2d2c0b688d3008a3d9c048800d16ee022443d80451ece21a47938cfd1dd63bfc2f68eaf1b2a34441df817b1c1e05d474d84630d3a29042338f7914421bc42df814d02da18341c083c908f637940d583c30fde373c22689770156207c23984c710ea2b144de8135119626ac28d81990d76290c78380a3009d02463b684691b062a5c10986e1003a27543f78783042101164f98577008a2dfa044c00d1b2a34440b683bf037e2a9446985ed1c1e1e5c3068eaf16f23d944f98b03041e2a4c6f281d903561a743f780651d3604c438787231b061b8479380891dfe3bac46e85351136038406086f3015633f425081a91ef20d9433b8b41168e)))) (q (q (ReplayFast.packedGroup 6 0x10a4196833112421fcc0348067061610e201cc4a7088e0f0a00dc00716ee006c01c8721169a01144ce82d905a618b45bc81270201011601c801b160a145c5a68b77000e0e7411c80e301f228945bc85c7141605e409389ed005e0cb419882bf13ce1df4138803107ae03f41c686eb0bd6080c30489810e3e0d5c3c3403996ee006c52481630316001c07382d30201006e003823916ee256400d8b4d021a289423583ad16f2049c022803900960afa01cca07160a2ddc432837d101a00cc13189890071011600381d30065006e5bb8a490316058c15f8b77000e2c144ac801b16f200ba01cc217007a26041c788848067281c390880d05fa0cd2017c39d0e6e1df40ea809b06a201e200dcb771492058c0c58b05000e2564549889b0c0a0afc411400796ee001c197800d005e1c84551800d006600bc5bb88d3000e00e400d83fb071e25a45048a070e421d5c19e8b4d10be1e440128c5f0fca01244e68866803700e4006802f16ee234c0038aa5008a273400d89d5009316fc390896908d20cf45828a0702a620345488a9718be20e42ae8263170e1f3c02440458e42011201cc05316ee001c05982df08f611c41fd838f123e0fbc006802f10be1e444698721169a2d7403988a1160a2de4285807b0072076c02b85be80a7001c006802f0e422ddc48f816b019a2fbc37885bf156a05a442f879111a62d345ae807303922c145bc81f7003603ac03d80c308f61b7455683c3066e124a019c00d005e1c8455180070a22075c5bb88d3001a00bc390823900a600345bb8239000e00bc469816900661c842bc8bef0de216fc0eb823310de2d740e48b0500e62de44eb84db018611e409f809b017606dc2e982a1136e1962029c969067a1d5c5038acd00a60e9c2df816703b629e40d382a114c6055432c40538e4211a454b8a9112d228245038b4d0f3e16fc0aa880d013219440e4883713ae273400d8839170e014c304811f175d014e375805304c6012605f81e4808b086c3ee8a59032a11f2019c72103ae0e9c119886f0b7e2fbc4e8841306fa285c5a980831152050c418882714b2052458287cc805f001c11c8b770f2e0114469802f0e4a1efc0b084ef00e6008a017cb77000e08e402288d30f2e00bc19e8869019a008a017c02f16ee001c0b48247029500be5bb800704720114469879710d200bc3df84ef00e6008a017c02f001a00cc2df88690f2e001c5bb88d3067a1d5c3f281450046275c00d80fb0796175c565805c808b13c419d402f801a00cc2df88690f2e001c11c8b7707ba05a4275824711a6136c4938045005e008a022c5bf124e24ac0d288690f2e2d2c3fe8145042a18fc041856902e61f942fd862516822bfc56b840b04762a3a019cb77000e075c4c1818b06d6234c00682f502aa16fc3df807108d20cf40198acb15c2008c022800d000e075c0aa87bf0b7e053404c4045841e084c5bc89d707b2283c05d85db054217d40fe892c80670cf4524811515062b9c0114007801a3abc11c8b771b2a18340228b4d0bda2d745bc8f6710f63bfc775801f0a760c840bd80590742001c22c818d1b0628240278f2700923a6c0198a3b06ba09c4032800d008a1c8442f8007031a2824019835d0b7a2ddc5a688d301b62a4454b887b00b228ec1388b5d16f214ec22c80491d363c9c2338f791b2a007c0bd83211dd63bfc7b385ed0c1a3abc0b18075001a1d9c5bb83a111a6027434c87eb0fb2196c15089270cb219d430740759bca06ac323869d1b9e207c0438025015600d405240658c7a191c34e80650bc218a2032cde51b9e207c04380ab02a2059446581f480672ddc022800d16ba2de443d853b00b22d3400384590e42234c0c680db15222a5c0248e9b1e4e360c02784671ef2365400f817b06422c147758eff1ece217c3cb860d08d619dc4ba8033006a37940d580630c8e021c057821080c72eec406855b139a234c38285d113f1001e43d8b7700b20e84022853b160a00343908b4d16ba2de407588d310be05a41e4891f00c6001c1998331083211ac5038a6900ca01145bb887b00b2001c19981e280cb01940b48b0511a6003411c8b7705be11ec36e8629025613a42f189e1007a20442c4839104f2047c28e87ba80cb18842448033004e227455d84a10bd60222019c7ed0119001e5bb891f0a7600345ae8b79079205a41d08b050e422d3407588d310be1e5c0bf83eb071e11ec003896112be0224079803314d20abc06085bd09f61134225876b04f206ea019c0ad02fe03ac42f850d00ae16fa003cb7707420fac23d817f071e247c29d800d16ba2de41e48169160a1c845a680eb11a6217c3cb823918b219dc4ba887f14d2001c0198a07001a02f42de808901821dac27d844d155a09e40ef4033855e09cc2f5847913022aec0958ac30065015e0ac838d079205a41d082390ece1dac3788aad07861eec124810b0552015c36a400791a61c8442f883b04d20b5c39586e50232177c39a873f1302001c2644059808a00345ae8b790a76119c7bc8d95003e05ec1908eeb10f63bfc7b388d30bda2d34390885f0f2e18347578d1102ea2a942df8aa3156a2fbc0e480251e4e3a6c67e89d7139a01645828b5d16f2234c5a6872116ee0194199841918be203404880fc80cb14ec0068b5d16f20f240b489cd13ae1c845f786f10b7e2ad45518aa5169a) (q (ReplayFast.packedGroup 6 0x8a00dc00f000e19b4003800f16ee07a45bc832f11a60e74330829f0a162c0c4f986f9032e00e45bb800f065e001c1ce8b7903d2234c4f986f9032e2c0c549889b003500e6020834e8037067c053400f8072001c006804500360a7c2b6879710be1f2428c8b77124618241ce834514763164503850116f2003c19889e7169a0eb439086e30472083430085cf160e16e41318771007a30b201cc01b11ba011443d879716ee001c1ce8239001a02e443487c912460a7c29185190c1218040078345068e28ec19889e70fe608ac195804304ea0f3c0958067007210e42fe809f0091010e58280cb057e011c1388042809309ec03e865f07fa03d4143881d0f0201dc0e6828a808f0cc41ce82bf124200b460c8990808b2ddc00385170036237414f8127008e01141ce8a3b047e12ac1a2404596ee001c00d88dd008a0034390812700962194582802f065a0cc41b682bf13ce22242e0814c808f2ddc003801b11ba01145a681270f3e2c144ac869b0c06264c503827f0b9e09c415f802e808b2ddc0038239031613540b182bf008a1cdc1698100808b2ddc0038959031608e426a8163057e006c46e8b05005d010e44785ce8037234c0238b4d008a28ec00387770eb22de45bb895f12c21cdc16982390406010c43d8b77000e006c022804706563a6c0068d950c1a3794005816f0356191c51d87770406360c24a801f0e42217c5a6875916f2119c7b383b51ef225845828823070e0e34775862f1e4e3bfc28985050a1a0424157805d1776021c18c80a502ee0f346e78bec8087012443d8b77000e01140238a3b0eee2d343ac8b7912c21e5c42f829f073a08e41a2868d17ea182402180590aaa179c50582af101a1b042dc86950226124a024c92113ce09d40958263007a060c54d81ea808f011451d800710f6003400d82391c1e3c9c19587770c5e011c13a816306ba05846e78e9b1b2a18346f2800b08c60b240d587ef0632257c4b082ad1dd63bfc0248053012a119c7b38f79003e207c5628177014a0172023c04516ee001c51d8737124201145bb800712be00344b082ad147618bc43d8777073a006c3cb8869009a25c402386ef164e114c2e188cd08d21ffc4028b41168e179c52386830cde2a445c382b10cb626c4320404d801a2ddc00d8045000e21ec1958a3b0eee18bc0298f670092383c6ca806503561fbc4118387071a3a6c7758f271ef201345a08b4715a2015c0348da71b520bdc289850503962e12034c79710d21f94233829f12be2584156860d1bca002c2318a3b073a3bfc1a2868d17ea18243438d110fea05b43ff880503561db423487ef1b062a4467e83190bd22c3c05281ff02ed01367bc800d16ee006c022800710f60cac51d87770c5e014c7b3879712be2584156804908ce21a46ca860d1bca002c7078e9b08c62c144118387071a3bac7938eff009a144c2828aa902120abc00f816f03561fbc18c805d014a1db40bb8d83034501365bb823900360114003887b065628ec3bb862f00921e5c14f886910460e1c1c68737073a0d14346804d045a01642aa85e714161bc436088bb0872124c03f807705f20c24037404196f22a4c44d8041014d01966e782c880af21a45a38b4112be2584156804908ce36543068de500163a6c2318eff0632015c374835d0b72007c3b6876b1b061e0c24a80a51776024a02ecf150a6225ac2cb80f1062d01664af896115aa1092029c95f12c20ab44f98533086901264348b050f2e2de454989f30eb21f040f8887c808b2ddc003801b0f2e08e458288cf008a2d340718a25075a2de4291804902c604ac5038b4d0406317c131803d03062a6c0f54049800e0a7c5bb839d00960e3c5038721160a296462f82af04e20bf415f81e1115e21aa022c00710f62ddc1ce8b0516de0a7c3cb88cf0a3208e402285230092058c4c18069025608ac0338039087a10e43b6844b096a01f420383ff07fa03d40c480770552088c45e8c1e8093006c5bb800710f6012c1c78049160a2dbc0228523053e1e5c4678519065608e4006886900b20cb419882bf06da279c01888890b82014c5f0805d0e1e29ac38f8605117e028444e86f100fa10ea02ecb7710f6001c5828b6f008a2f840068523053e1e5c46785190472015c378843b0eda11a403e8a9b07ed014e43d8b77000e0cac006801b047208ac0188869070e0e3c1c68049160a2dbc0228523053e1e5c467851900ba1c3c535871f117e01dc02980a080bb146402e876d08d21d9c03e8a9b145e1014172405d853e10e43788a2080b300344348b77000e21ec1ce8b0516de011414f8797119e146439b8023068a24845f0804d0f7e2884378830b0875015e4348a2080a71bc445d404b90460eac214404980362ddc43d8007160a2dbc02284670a4600346ca860d1bca002c1958e9b1c1e118c14f8f790f2e233c28c8eeb1e4e3bfc33e89a71ece282c024898300ce373c21e82c912ee06ac3f78319014a046c0bb404996ee21ec003839d160a006c4d38a0b0cfa3d9c5b7804508ce148c0068d950c1a3794005832b1d36383c231829f1ef21e5c46785191dd63c9c77f886900460cc415f892104e2012c31082af1a2233f42f5816d157606c40d5889d01021fbc0728319158a05dc052814f113201f4359404596ee001c5828b6f053e1e5c467851916f22a4c44d86051046) (ReplayFast.packedGroup 6 0x15d201dc38315e2264c13f8981055e07ac2fa82710b722a443888a45027a21740f3858b0ae900e608384250072266c26740398c36293c39180c4805300a4469803a80532ddc003801b053e007411c81210a7a15040198039006e01141ce8375065a0cc44f3871f005200fc18a4045808a005c003812116ee14f40228019007200dc001823900360e7414f888b008e21a41a2860908721bc43cb8b050ef61fc431f8ad5112a26c4220404796ee001c090853d0a822c1408389a712be109200bc00d1b2a00746c182b5002e119419081ab02f62ddc003853d0f2e006c28c800f1d36191c0908b051552281c43f8961055a3c9c2c78f6700323bfc3068de5000615040198eeb004a21a418c87c90a6212542638bbb1196056c4d5887502ee2b147078b4b044a03ac5564045800e04845bb853d0a8200cc00d829f0d9200e429b852d0a2e049c21f8439008a2ddc003852d0a6e048429e85410066042c223801b006e2c1411c895901a2035c1b78387055217d40e18245130209dc0f782ea808b0104085851704720e7414f8345013607bc0fd877d06fe0e1c08182a880830dd4196833101d20afa01cc03911a600ea01cc8d3007100ee5058b77000e1504090853d020e2c144d3895f0ac900e6003812116ee14f42a08033160a08e400d839d053e14dc296803900760dbc51d832d06620114020879710fe22f422183470216017c06a403b96ee001c29e80391dfe003409085410eb23d9c019801b053e1b24775801d0472360c1ce85370a5a365401d8de50c1a1e5c005804106821a3428c800f1d363c9c00f816f092a16943238043070e04240128bbb0632131c465815b135621d40bb83cd1b9e2fb2022c00702422ddc29e854100662c1411c801b073a0a7c28b813d028e00c400a82e6808722f432d805f00c20352020c00d10d22ddc003853d0f2e00e40208a0702421504019801b053e124c22183c30a321bc40d982ad01810106003812116ee2c1400d839d053e10643cb8aa900d900ee28b8137094500e60038b770a7a21ea01acb77000e14f443d403396f22a4c3ac89f31136236c46c8107039d00be0358133186a1c7a012c2b508ca0c840d5860d1bca021c5dd8c168047236c58387a104fe264c578401d96ee001c2a084be80372ddc003853d0a82048400688d305862de400d802f007600f4018802312c2257c79381eb0aca0ab46118a91152e2b8c56a8b8d1dd600741d088d30d020adc33f82050fca0a840938698803b3bfc74d82c31ece2de425f8d830bda3abc6ca8d11101a19441df816d0dc233f4707817b003a118c3f780350d3a0092011c99912ca259c4cb8022805f2ddc0038541001a12fc11c812105862de40178e0f044a1c7c00d895f11a625842b28a09184616f450582ad03d628ec4328bef15462ad44068393038a072c48088f7116a24b415089790ad60e1c44280d10c3a15bc53780a9035900be0178e9b001a2ddc003801b0a7a3bac4b081210a82257c469856515aa07ac54b8a91055a3c9c4ac8eff05863d9c5bc85ed1d5e3654328801f02de061c231869d006a131c465815b135621d405587ef1b9e1a82017cb77000e006c5828961024215044af8c230b7a09c4469856515aa2b8c0f58a9715220ab44ac823905862de41c583050afe23e448188fd110a2e3445a892b125a25ec10482a10022194433c82f2804b131c05581a0803700bc77f8b77000e14f43cb8541024200341618f6716f212fc6c188d30bda3abc6ca8aa51dd6007c5828c57064205ec5788a071e4e006c01d803d006e3a6c0198e0f08c61a740128a67102224ec30c84c71196056c4d58875008602aa012c5bf004a21a41618f6716f2234c234876b14422a5c02d87ed098e06ac46587ef0089006e5bb80070a7a00346ca801f02f6150425f8d831dd600bc77f823902420b0c7b38b790bda3abc29b852d00721c94390871f1c1e03b4020838b1d36118c34e84c70086006a020cb77000e14f42a0800d097e14dc296802f047204841618b7900721c9438f80ed0e42383c793879718ae282c582887f1b2a007c0bd8d831dd63bfc7b385ed1d5e034408580411d36118c34e84c71196056c4d58875015603743f74045843e056a021c0dd0fdd010611c849b037a16d201ccb77000e14f43cb8121160a2bc40068d95003e05ec1908c570cee150425f8d83009e3bac2df802510d200bc77f860d05863d9c5bc88d30bda3abc234876b14422a5c02d87ed1bca06ac01c838b1d36191c34e84c700361fbc04380631c1d00e600688691442234c5bb80070a8211a43cb8c5714162c1443f85bf047204841618b790a6e14b444280d103fa042c5d3892c8067317c1c9402f96ee001c29e81210031008e1028c22803704841c580ab1e4e068200ac361068e015402880d8801f2ddc003853d160a02dc467400796ee003c1978b77000e18bc01c800d00361c840078015079600bc1ce8737053e142c27082d905a60d14008834f160a01cc3048a63124613341378022805f001c5bb802f003615b43178b4d1396085c5038a0900820fac46b80328083275c1d28607061900be00a800716ee2c144ac802e802b003c039800710462ddc5bc889b152627cc46e8015028100e642f801b801e001c336801a8047000c2d984931849006e5bb800f065e08e4116886f0036234c1e5879700e6))) (q (q (ReplayFast.packedGroup 5 0x80414f84490bfa070c20281808013007401b801b0052129c5bb8007160a08e41ce85370a5a150403e889d007630bc08780d101ae0e3c55e4001820e109430d80010e4a00b400840058052001c0908b770a7a2c1400e823900360e7414f8015004e1e5c00c889d00120dbc51d887f00160054006886916ee001c29e8797160a04840048a3b15e22c8c00e832d0662279c43f80290062281c013889d0a8200cc11c801b053e124c2fe86c1005e00d413682af000a17ac300897d0ff626fc4dc863f05de21da005c8bd068e0d8402f806101a62612004cb77000e14f400a8797003600e428c800f1d360484793800d005200c429b84a70a5a141408b89f31ece006477f8d950c1a3794005854100663bac00e82391b060e7467e801f02de12540d5864700120d040218387021200945dd8319098e232c0ad89ab10ea05dc56283cd1c1e167c189821d0cb900265bb80070a7a00543cb801b007214640078e9b001a36543068de5001600a40188a09160a21fc1ae816f0356191c00e8d83092a007c5038961055a21a43f287c9024215045838a8715363c9c28289f31ece006477f802700663bac2968687004a2eec18c8009002600f40108525051e0a1a01ecb8304da131c00288cb04de056c17e89ab101a21d47078092801300740068b77000e14f401480150f2e00c45038b05007221fc4b082ad10d228241ae85b90ed614643f28291024215045838a8704e210cc2828027006608e401f800d10d216e43b58b77000e14f43cb87e505221f240908541150e2a5c5488a9b006227cc00c80330472006c1ce852d004204bc287852503821a4c403803d02c61fd427c83251242182427e867906fe196c1b38009070e14bc1b1403f84da0a0412f89e702561a4a01cc00702422ddc29e8015003200342a080330052006c1ce84230f2e00c400e8027113a0a7c04b8aab068a17f4360826d0c1204cc5038797160a21a43f88ad5006a0abc13985eb124200e44be403b930a00e61c7837e806b02f442140318a7a15040908107084a257c62b4015800e04845bb853d0a8200cc582801d0472006c1ce829f0a6e14b428b8127026e00d41b78a3b065a0cc415f89e704e200c4442871f13020d5c00a8b05024200e44c98a070f42233a00ac0150f0e124c30485fd03e607ec1188c59101a158c07e4035800e04845bb853d0a8200cc28b801b053e04dc00e812700520e7401a8aab163609b432f809712c2257c09482711845008e5828959075a00e450380230066049401d812512b22c143cc879f0f4a1e840f585b9152e0ab41ce84ff148a21bc42e8231030a26042fa87110efa279c1bf81e7071e) (ReplayFast.packedGroup 3 0x43cb8031003a009c0908019000a00dc00d8541006608e41ce829f11160d143048a09140e22743cb8003160a21a4491800912c22b541ae82ad160e1fc42dc81eb0d821dac54d84050aad00262208a6311fd0006002800702422ddc29e85410066006c093804116ee006c002801d000e048429e85410066049c28b803704720e7414f85370a5a00045bb801b000a145c00e8037001a001c090853d0a8200cc5828239053e14dc296895900461bc422485fd0216034406b838f070e17d40e1898112fa1c7c175889d02ce026c0f3813c80032c6c1a2809b0efa0004504800912c20d741bf8b0704e20e1c0f581291536)) (q (ReplayFast.packedGroup 1 0x282c3cb80308003001c0908b770a7a1504019801d0472001401b80030002001400b400380060dbc196833113ce00ac0684003801a2ddc00380290a7a) (ReplayFast.packedGroup 0 0x5ba8b71000e048400089fd018d00065bb80070002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x848000420a000008080009000000000000080009000000810200004000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x848000420a000008080009000000000000080009000000810200004000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x848000420a000008080009000000000000080009000000810200004000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 45, 52, 59, 84, 87, 103, 156, 159, 175, 183, 205, 207, 213, 218, 235, 238, 243] 0x848000420a000008080009000000000000080009000000810200004000000 hsat ?_ (by rfl)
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
    exact (j17.mp hpred)
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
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
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 106 ≠ false
    have hv : Q7.OrbitH7.ext p d 106 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 119 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 54) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 54 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j16.mp hpred)
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
