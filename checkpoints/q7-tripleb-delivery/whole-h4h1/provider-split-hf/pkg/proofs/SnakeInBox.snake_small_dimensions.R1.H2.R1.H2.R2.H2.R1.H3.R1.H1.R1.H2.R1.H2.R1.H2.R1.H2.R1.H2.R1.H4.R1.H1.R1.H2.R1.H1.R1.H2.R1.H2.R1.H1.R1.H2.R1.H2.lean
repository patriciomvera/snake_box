import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1e639c718a3)) (.fork (leaf 0xda1ac3282d) (leaf 0x125643484))) (.fork (.fork (leaf 0xca15424845) (leaf 0xbbd702de)) (leaf 0x34c3985b0ae15029c43026))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x2023e47a8b9)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x2b03603c0600b215024018) (leaf 0x12c828)) (leaf 0x1c634c61883)))) (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x1da3ac728ad)) (.fork (leaf 0xfe1dc39837) (leaf 0x142854))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xd9dac248)) (leaf 0x1722dc4b837))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xda19426845)) (.fork (leaf 0x1ba2844e81d) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xda1a432845) (leaf 0x1338b6)) (leaf 0x1aa34c62855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1d239c728a9)) (.fork (leaf 0x1e61d439833) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xcad8e240)) (leaf 0x1da2f45682d))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14e86c))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x1005f93f0)) (leaf 0x1de3446788f)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1458da))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x128820)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x17e2ec578ab)) (leaf 0x14227c4c821)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1368bc)) (leaf 0x1f23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(prev h 3 3 (by decide))⟩,(low h 83 [84, 87, 91, 67, 115, 19] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(inc h 11 7 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 106 [105, 98, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 7 5 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(prev h 22 7 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(pinD h 15 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xde19c2782f) (leaf 0x12d653278))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xc357f2fc)) (leaf 0x1d62b4558a3))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x4e01c)) (.fork (leaf 0x1a626c49883) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xfb5ef25c)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x2023c4768d1)) (.fork (leaf 0xfa1ec3585b) (leaf 0x145683504))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0xdf5b736c)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x2023f44087d)) (.fork (leaf 0x1be2fc4f897) (leaf 0x2b5))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x110e1a432)) (leaf 0x1ee35c63897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1de3ac718ab)) (.fork (leaf 0xea1cc32855) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xd259d338)) (leaf 0x10e1b1))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0xee15c1b817)) (.fork (leaf 0x1722844c889) (leaf 0x1518f2))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x106605262)) (leaf 0x1a233c64851)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x15623c45883) (leaf 0x1478de))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xeb5cf252)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x1021041f821) (leaf 0xb2d5e2ba)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x11de34270)) (leaf 0x2023846c8d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(prev h 5 4 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 21 4 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(prev h 13 4 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 27 5 (by decide))⟩,(up h 107 [99, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 9 6 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 24 5 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 16 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 16, 64] (by decide)),(prev h 0 6 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 31 3 (by decide))⟩,(up h 112 [108, 104, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ea3b472865)) (.fork (leaf 0xfa1b42682d) (leaf 0x12964b276))) (.fork (.fork (leaf 0xae12423843) (leaf 0xbfd782ee)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x16224446889) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0x12d8aa)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1de3ac738af)) (.fork (leaf 0x1021e43a869) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xc214426849) (leaf 0xdcdb224a)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xf61ac2d84b)) (.fork (leaf 0x14227c4b88f) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xea19422825) (leaf 0x10e615266)) (leaf 0x3d06c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1d239464869)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xced96242)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x19222424809)) (.fork (leaf 0x114197) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x1035ff260)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ea3545a875)) (.fork (leaf 0x15224444809) (leaf 0x14d693524))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xe7dc8250)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0x104139) (leaf 0x1d239c728e3)) (leaf 0x1c629c51883)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x1378be)) (leaf 0x1fe37c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(prev h 4 4 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 12 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(inc h 26 7 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 8 6 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 23 6 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 15 7 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(bitC h 27 0 1 (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1021c434851) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xd212422809) (leaf 0xc758723e)) (leaf 0x1d62bc5588b))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x6d05a)) (.fork (leaf 0x1aa2744c895) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x12f8ae)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0x10111b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1021f43d875) (leaf 0x148689288))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x12789e)) (leaf 0x1101b9))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x14227c4e89b)) (leaf 0x3785f0a013e2684b08e)) (.fork (.fork (leaf 0xde1a433847) (leaf 0x113e2043e)) (leaf 0x1b235c6a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x108175) (leaf 0x141852))) (.fork (.fork (leaf 0xde14427847) (leaf 0xd5da4346)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0xee19c1b827)) (.fork (leaf 0x1762744d88b) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x10960b414)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x10e18d) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xeedd63aa)) (leaf 0x2023045f8b9))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xb6d66234)) (leaf 0x1ce2a4538a3)) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x121e3c272)) (leaf 0x1d6394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 6 5 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 22 1 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 0 (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(pinD h 14 1 (by decide))⟩,(bitC h 27 1 1 (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(prev h 28 4 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(prev h 10 6 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 25 4 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(prev h 17 7 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 1 7 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(inc h 32 4 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ea39471865)) (.fork (leaf 0xe21b42682d) (leaf 0x13b846))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0xbdd742e6)) (leaf 0x1131a7))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x110a1f)) (.fork (leaf 0x12223c46889) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0xf4de2258)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1e23bc758e7)) (.fork (leaf 0xee1cc2b837) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xdbdb024a)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xee19c2b847)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xd219422825) (leaf 0x10d613266)) (leaf 0x1ea3746a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1d239c64869)) (.fork (leaf 0x1e61ec39833) (leaf 0x13666527e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x121892)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x18620c21803)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x1025fd260)) (leaf 0x1de33c6388f)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x14624c41803) (leaf 0x14c691520))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0xe65c5388)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1de3ac678cb)) (leaf 0x1822844f821)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x117e2826c)) (leaf 0x1fa3746a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(prev h 3 7 (by decide))⟩,(bitC h 18 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(inc h 19 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 12 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(inc h 26 5 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 23 4 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(prev h 15 4 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 80 [79, 96, 16] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 29 5 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1021c43786d) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xb212423809) (leaf 0x11f80e)) (leaf 0x1762bc558a3))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x5b036)) (.fork (leaf 0x16a2744a893) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xfc5f13e0)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ee3cc69873)) (.fork (leaf 0x2f43e83f07c0f61c83503a) (leaf 0x146685508))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xe05b9370)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1ea3545a895)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x2bd))) (.fork (.fork (leaf 0xee1a433863) (leaf 0x111e1c436)) (leaf 0x1c23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1d638c658ab)) (.fork (leaf 0x1ea1d432855) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xd45a1246)) (leaf 0x1ea2e45a8a5))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0xda19416825)) (.fork (leaf 0x13e2744d88b) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xe619431823) (leaf 0x132834)) (leaf 0x1e234467851)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x15a2744688b) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xed5d3254)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xb4d62234)) (leaf 0x1111a5)) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x11fe38270)) (leaf 0x1e639c728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 21 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 29, 125] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(prev h 13 6 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(prev h 27 7 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 10 3 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 17 4 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 1 3 (by decide))⟩,(bitC h 17 1 2 (by decide))⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 31 7 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xde1ac3382f) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x11e80c)) (leaf 0x1d22e454889))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x5)) (.fork (leaf 0x340580a012223846010) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xf8dea25a)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1de39c678af)) (.fork (leaf 0x1021e434839) (leaf 0x144681286))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x12681c)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xea1cc32863)) (.fork (leaf 0x13e26c4b88f) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x10fe18268)) (leaf 0x1be35c69857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1181e9)) (.fork (leaf 0xf21d439865) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xa21342580d) (leaf 0xd0d9a244)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0xde13c1780f)) (.fork (leaf 0x1722644b889) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x1318b2)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1922a444809) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xe95cb252)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0x2782f03e04007a0e81a01c) (leaf 0xb0d5a2b2)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x11be3026e)) (leaf 0x1be33c4f85f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 20 6 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 27 3 (by decide))⟩,(up h 107 [105, 111, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(bitC h 51 1 5 (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(inc h 9 3 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 24 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 16 3 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(low h 30 [29, 32, 26, 14, 62, 94] (by decide)),(prev h 0 2 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 30 6 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0xf61d439863) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x120810)) (leaf 0x1d62ec5582b))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x610a212422843084)) (.fork (leaf 0x1aa2d44a815) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xff5f725e)) (leaf 0x1be344678cb)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1021f43a83d) (leaf 0x14968b288))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xe35bf24e)) (leaf 0x17a2ec5589b))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1da394568a5)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x114e22442)) (leaf 0x1b235c4c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0xf21dc39837) (leaf 0x13e675282))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xd7da8248)) (leaf 0x17e2e45b837))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0xee1cc1b833)) (.fork (leaf 0x17626c4581b) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0x10a60d418)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1141f7)) (.fork (leaf 0x19e2444788b) (leaf 0x1498e2))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xf0dda256)) (leaf 0x1a631c61883))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0xb8d6a236)) (leaf 0x1ce2bc538a3)) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x13a844)) (leaf 0x1e63ac738e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 22 5 (by decide))⟩,(up h 103 [104, 101, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 14 5 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(prev h 28 6 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(inc h 11 3 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(prev h 25 6 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(bitC h 58 1 3 (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 18 4 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 2 4 (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1da1b43584d) (leaf 0x126645274))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xbcd722e2)) (leaf 0x10d1a7))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0xf3de0258)) (leaf 0x1aa324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0xee1cc33837) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x12589a)) (leaf 0x1ee2dc53837))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xbe15c27847)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1558fa))) (.fork (.fork (leaf 0xea1a432825) (leaf 0x10ce12266)) (leaf 0x1ba3646a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1e23a4738c9)) (.fork (leaf 0xf61cc31833) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xd613425843) (leaf 0xcbd9031e)) (leaf 0x1622bc4782f))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x12620c09803)) (.fork (leaf 0x1ae27c4b893) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x1308b0)) (leaf 0x19e32c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x14622c41803) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xe5dc4250)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1be35c678c7)) (leaf 0x1c22844f891)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x11762726c)) (leaf 0x1b23544c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(prev h 3 5 (by decide))⟩,(bitC h 18 1 0 (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(inc h 19 3 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(inc h 26 4 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 7 7 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 15 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 29 4 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1de3a4738a7)) (.fork (leaf 0xfe1bc2782f) (leaf 0x13d84a))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xc4581300)) (leaf 0x1d62ec568ab))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x5702e)) (.fork (leaf 0x16a2644a893) (leaf 0x14c868))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xfbdf025c)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0xfe1ec3585b) (leaf 0x145e84506))) (.fork (.fork (leaf 0x104151) (leaf 0xdfdb836e)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1be33c4f88f)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x2b9))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x11161b434)) (leaf 0x1ee35c4b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1de3ac658ab)) (.fork (leaf 0xf21d432855) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x123816)) (leaf 0x1ea2f45c8b5))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xd619431823) (leaf 0x107607262)) (leaf 0x1c234467851)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x12a8a4)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x1021041c821) (leaf 0x11a804)) (leaf 0x348390560a814a28842024)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x11ee36270)) (leaf 0x202384688a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 5 6 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 21 5 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(prev h 13 5 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 27 6 (by decide))⟩,(up h 107 [123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 24 7 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 16, 64] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 82 [81, 84, 86, 66, 114, 18] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 31 5 (by decide))⟩,(up h 112 [104, 128, 80] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1da39452865)) (.fork (leaf 0xe21bc3382f) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xc0d7a2f2)) (leaf 0x1722a452889))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1a228448889) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xf7de825a)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1de3ac678af)) (.fork (leaf 0x1021e43a839) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xdd5b324a)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x20238440861)) (.fork (leaf 0x17e2844f88f) (leaf 0x15787e))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0x134838)) (leaf 0x3706c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xa213425845) (leaf 0x122814)) (leaf 0x3b85f0b015e2a85308e))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xba1340e80d)) (.fork (leaf 0x13225c4a889) (leaf 0x150870))) (.fork (.fork (leaf 0x10218428821) (leaf 0x103e00260)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1111f5)) (.fork (leaf 0x15226444809) (leaf 0x1468dc))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x129822)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1de3ac738e3)) (leaf 0x16a2a4528a3)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x11ae2e26e)) (leaf 0x1fe37c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(prev h 4 6 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 20 4 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 12 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(pinD h 27 0 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(inc h 23 7 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(bitC h 57 1 2 (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 30 4 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ee39c63867)) (.fork (leaf 0xf61dc3a873) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xd214424809) (leaf 0xc7d8830e)) (leaf 0x1d62ec558a3))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x79072)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14d86a))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xfedf625e)) (leaf 0x1d633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1021f43d83d) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xe2dbe24e)) (leaf 0x1171b9))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x17e2ec4f89b)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0xde19c31847) (leaf 0x114621440)) (leaf 0x1b235c64859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0xf21dc39867) (leaf 0x13de74282))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x124818)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1622b41882d)) (.fork (leaf 0x17627c4d893) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x109e0c416)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1101f7)) (.fork (leaf 0x11218d) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x12b8a6)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0xaa12422843) (leaf 0xb7d68236)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x122e3e272)) (leaf 0x1e6394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 6 6 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 22 4 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 14 4 (by decide))⟩,(bitC h 27 1 5 (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(prev h 28 5 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(prev h 25 5 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(bitC h 58 1 1 (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 2 2 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(inc h 32 6 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1da3a4728c5)) (.fork (leaf 0xda1942682d) (leaf 0x128649276))) (.fork (.fork (leaf 0x107145) (leaf 0x11d88a)) (leaf 0x1622a453889))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x2023f4768dd)) (.fork (leaf 0x1a224447889) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0xf5de4258)) (leaf 0x1ca35462845)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1ee1dc33857) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xdc5b124a)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xba16c2684b)) (.fork (leaf 0x14227c4d897) (leaf 0x15687c))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x10de14266)) (leaf 0x3d06e0d81aa3104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1e23a472869)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xcdd94242)) (leaf 0x17e2bc4782f))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1322240c809)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x102dfe260)) (leaf 0x1de33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x18628c41803) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0xe6dc638a)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1ea3cc6a8d3)) (leaf 0x14e29451883)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x118e2a26c)) (leaf 0x1c237c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(pinD h 4 1 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(inc h 19 7 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 12 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 26 6 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 8 4 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 23 5 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(prev h 15 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 29 7 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1d239c53867)) (.fork (leaf 0x1021c437851) (leaf 0x13065927a))) (.fork (.fork (leaf 0xa212422809) (leaf 0xc658523e)) (leaf 0x1762bc5588b))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x6604c)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xfcdf23e2)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x10317b) (leaf 0x1448d8))) (.fork (.fork (leaf 0xea15422815) (leaf 0xe0dba372)) (leaf 0x1f22e45a839))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1be35c4f897)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x63e))) (.fork (.fork (leaf 0x1ce1a433863) (leaf 0x11361f26a)) (leaf 0x1f23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1d632c5586b)) (.fork (leaf 0x102175) (leaf 0x13be70280))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xd55a3246)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x7e0dc17827)) (.fork (leaf 0x13e2744d81b) (leaf 0x1528f4))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x108e0a264)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x106121) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x3183305609c11a2284200c) (leaf 0x1488e0))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xee5d5254)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0xc611421803) (leaf 0xb5d64234)) (leaf 0x15e2a4538a3)) (.fork (.fork (leaf 0x1d61ec3686b) (leaf 0x1398c2)) (leaf 0x1ce394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 6 3 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 21 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(prev h 13 7 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(finish h)⟩⟩,⟨⟨(up h 51 [52, 49, 115] (by decide)),(inc h 28 3 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 10 5 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 25 3 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 2 (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(low h 70 [69, 66, 78, 86, 102, 6] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 17 6 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 1 5 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩,⟨⟨(up h 53 [54, 61, 117] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xde1ac2782f) (leaf 0x12c651278))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xc2d7e23c)) (leaf 0x1762bc568ab))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x7)) (.fork (leaf 0x1a625449883) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x12e8ac)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x114a27)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xdedb624c)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x108133) (leaf 0x2023c440871)) (.fork (leaf 0x1be27c4d88f) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x110619430)) (leaf 0x1ee35c69857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1da3ac658ab)) (.fork (leaf 0xfa1d439865) (leaf 0x1408d0))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xd1d9c244)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0xba1540e815)) (.fork (leaf 0x1422644a889) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xce19431843) (leaf 0x105e04262)) (leaf 0x1c2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1f23dc738d7)) (.fork (leaf 0x13623445883) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xea5cd252)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xb1d5c2b6)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x138840)) (leaf 0x2023846f8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 5 3 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(conC h 9 (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 13 3 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 3 (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 27 4 (by decide))⟩,(up h 107 [105, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(inc h 9 5 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 24 4 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 16 5 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(prev h 0 4 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 112 [111, 128, 80] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1e61ec3a873) (leaf 0x133e604be))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xc9d8c240)) (leaf 0x1da2f4568a5))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x640a813024043084)) (.fork (leaf 0x16e27c4c897) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xffdf825e)) (leaf 0x1a233c6588f)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1021fc3d86f) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xe3dc037e)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ee39c5b8a7)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0x115623444)) (leaf 0x1c23646a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1e23b4758ad)) (.fork (leaf 0xf21dc2b837) (leaf 0x13f677282))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xd8daa248)) (leaf 0x1722dc53837))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x20230440841)) (.fork (leaf 0x1ba2844e895) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x10ae0e41a)) (leaf 0x10d1d3)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x2023e47b8d9)) (.fork (leaf 0x15e27c4788b) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xf1ddc256)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0xb9d6c236)) (leaf 0x1ce2dc578a7)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x124e42274)) (leaf 0x1d639c718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 7 3 (by decide))⟩,(up h 86 [82, 94, 118] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 22 6 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 14 6 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(prev h 28 7 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(inc h 11 5 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(prev h 25 7 (by decide))⟩,(bitC h 40 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 18 6 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 2 6 (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 33 3 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1e63ac718c3)) (.fork (leaf 0xda1ac2682d) (leaf 0x125e44274))) (.fork (.fork (leaf 0xca15426845) (leaf 0xbc5712e0)) (leaf 0x34c2d8570a814e28843026))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x2023e4748b9)) (.fork (leaf 0x19e27c4780f) (leaf 0x14a864))) (.fork (.fork (leaf 0x109159) (leaf 0x12c8a8)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1fa3b4758ad)) (.fork (leaf 0xee1cc33857) (leaf 0x1428d4))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x12581a)) (leaf 0x1ee2e45b837))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xea1942a845)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x15587a))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x10c611266)) (leaf 0x1aa34c4a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1d239c72869)) (.fork (leaf 0x1e61ec3b873) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xb613425843) (leaf 0xcb58f240)) (leaf 0x1da2b44682d))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x11620c05803)) (.fork (leaf 0x16e27c4b893) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x130830)) (leaf 0x1be33c6584f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x12622c41803) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x1288a0)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x1ea3946a8c5)) (leaf 0x1822844f891)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x116e2626c)) (leaf 0x1f23646a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 3 4 (by decide))⟩,(low h 83 [84, 81, 87, 91, 67, 19] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(bitC h 43 0 4 (by decide)),(pinD h 19 1 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(inc h 26 3 (by decide))⟩,(up h 106 [105, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 7 6 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 29 3 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1de1bc3382f) (leaf 0x12de54278))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xc3d802fe)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x4f01e)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xfb5ef3dc)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x2023c4768b1)) (.fork (leaf 0xfe1ec3985b) (leaf 0x145e84286))) (.fork (.fork (leaf 0x102151) (leaf 0xdfdb824c)) (leaf 0x1822e45a839))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x2023fc4087f)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x2b7))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x11161b268)) (leaf 0x1ee35c63857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1ea1d439865) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xd2d9e33a)) (leaf 0x17a2e45a8a5))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0xba16c0e81b)) (.fork (leaf 0x1b22844c889) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xd619431843) (leaf 0x106e06262)) (leaf 0x1c234467891)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x19626c45883) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x12a824)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x1021041e839) (leaf 0xb355f2bc)) (leaf 0x1ca2d452825)) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x11e635270)) (leaf 0x2023846c8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(prev h 5 5 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 21 4 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(bitC h 39 0 0 (by decide)),(inc h 13 5 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 27 6 (by decide))⟩,(up h 107 [99, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 9 7 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 24 6 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 28, 64] (by decide)),(prev h 0 7 (by decide))⟩,(up h 82 [90, 114, 18] (by decide))⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 31 4 (by decide))⟩,(up h 112 [108, 128, 80] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1da39462865)) (.fork (leaf 0x1da1b42682d) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xce12423843) (leaf 0xc05792f0)) (leaf 0x1622a452889))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1a224446889) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xf75e725a)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1021e43a859) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xe214426849) (leaf 0xdcdb2362)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1a233c2884f)) (.fork (leaf 0x17e2844f897) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x10e615428)) (leaf 0x3d06e0d81aa3484a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1d239454869)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xcf597242)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x7a0b40e80d)) (.fork (leaf 0x115197) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1021842c821) (leaf 0x1035ff3fc)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3e83f07c0f51e43906a074)) (.fork (leaf 0x19224444809) (leaf 0x14685c))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xe7dc838e)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x1da3ac728e3)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x11a62d26e)) (leaf 0x1be35c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(prev h 4 5 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 20 3 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(prev h 12 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(prev h 26 7 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 8 7 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(bitC h 10 1 4 (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(prev h 23 6 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 122 [121, 124, 126, 114, 106, 58] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 15 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 30 3 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1de39c53867)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xb214424809) (leaf 0xc758730c)) (leaf 0x1d62bc5582b))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x72064)) (.fork (leaf 0x1aa2d44c895) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xfe5f525e)) (leaf 0x1d633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x10311b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1021f43d86d) (leaf 0x148689510))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xe25bd24e)) (leaf 0x1141b9))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x17a2ec4e89b)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x11462126a)) (leaf 0x1c23646b859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x10a175) (leaf 0x13d673282))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xd65a5348)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x620bc1682b)) (.fork (leaf 0x1762744d81b) (leaf 0x153876))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x109e0c264)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x10f18d) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x12b826)) (leaf 0x19631461883))) (.fork (.fork (.fork (leaf 0x9a12422843) (leaf 0x11b806)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x12263d272)) (leaf 0x1d6394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 6 5 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 22 3 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 1 (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 14 3 (by decide))⟩,(bitC h 27 1 3 (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 28 5 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(bitC h 57 0 4 (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(prev h 10 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 25 5 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 38] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(inc h 32 5 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ca38c52865)) (.fork (leaf 0xfa1b43282d) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x103145) (leaf 0x11d80a)) (leaf 0x15229c52889))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x2023f47a8ed)) (.fork (leaf 0x14224447889) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0xf55e3258)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1e23bc758cf)) (.fork (leaf 0xee19c2b837) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xdbdb035e)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xa213c2684b)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x185703604))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x10d613424)) (leaf 0x1aa3144a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1d239c54869)) (.fork (leaf 0x1e61cc31833) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xcd593242)) (leaf 0x15e29c4782f))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x12222408809)) (.fork (leaf 0x16e27c4b817) (leaf 0x14f86e))) (.fork (.fork (leaf 0x10aa13) (leaf 0x1025fd3f8)) (leaf 0x1de37c6784f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x18624c41803) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xe6dc6250)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1b235c6a8d3)) (leaf 0x1c22844f821)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x11862926c)) (leaf 0x1ba3544e85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(pinD h 4 0 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(inc h 19 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 12 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(prev h 26 5 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 8 3 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 23 4 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(inc h 15 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 80 [79, 112, 16] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 29 6 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1ee3a473867)) (.fork (leaf 0x1021c437869) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xd212423809) (leaf 0x11f88e)) (leaf 0x1d62bc558a3))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x5d03a)) (.fork (leaf 0x1aa2744a893) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xfcdf225c)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1e638c69873)) (.fork (leaf 0x102a03) (leaf 0x144858))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xe0dba24c)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x17e2dc4f897)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x2bf))) (.fork (.fork (leaf 0xd219c31847) (leaf 0x13583a)) (leaf 0x1b235c6a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1d638c5586b)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xd4da2246)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x15a29416825)) (.fork (leaf 0x17627c4e89b) (leaf 0x152874))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x1328b4)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x3183305609c1202344200c) (leaf 0x148860))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xeddd4254)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0xb5563234)) (leaf 0x1131a5)) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x139842)) (leaf 0x1ce394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 21 7 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 13 7 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 10 4 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(low h 70 [72, 66, 78, 86, 102, 6] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 17 5 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 1 4 (by decide))⟩,(bitC h 17 1 3 (by decide))⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xfe1bc3582f) (leaf 0x12be50278))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x11e88c)) (leaf 0x3a05c0b015229852028))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x85)) (.fork (leaf 0x12e25449883) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xf95eb25a)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1de33c5786f)) (.fork (leaf 0x1021e42c839) (leaf 0x144e82286))) (.fork (.fork (leaf 0xe214426811) (leaf 0x12689c)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x2642c83903a0680cc11012) (leaf 0xee1cc33863)) (.fork (leaf 0x1be27c4d897) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x110619268)) (leaf 0x1ae34c63857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1de3b4758ab)) (.fork (leaf 0xf21d439855) (leaf 0x140850))) (.fork (.fork (leaf 0xda14426845) (leaf 0xd159b244)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x420740c815)) (.fork (leaf 0x1b22644b889) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x105603262)) (leaf 0x3b86f0d019e3286308e)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1f23dc798b7)) (.fork (leaf 0x11e23445883) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xe9dcc252)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x10213d) (leaf 0xb155b2b4)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x11c63126e)) (leaf 0x116a2b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 20 7 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(low h 25 [26, 29, 17, 9, 57, 89] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 27 4 (by decide))⟩,(up h 107 [105, 99, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 9 4 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 24 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 16 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(bitC h 29 0 0 (by decide)),(prev h 0 3 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 30 7 (by decide))⟩,(conC h 10 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1e23a4738e5)) (.fork (leaf 0xf61d439833) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x120890)) (leaf 0x1da2b45582d))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x2402803004003004)) (.fork (leaf 0x13e2644b893) (leaf 0x168eca592))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xff5f73ec)) (leaf 0x1de344678cb)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x14968b514))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xe3dc024e)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ea3945a8a5)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x11562326a)) (leaf 0x1c23646a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1e23b4758e5)) (.fork (leaf 0xf21dc33857) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xd85a9248)) (leaf 0x1ee2e45b8a7))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1722dc1c837)) (.fork (leaf 0x1422744d895) (leaf 0x154878))) (.fork (.fork (leaf 0xca18c22825) (leaf 0x10ae0e264)) (leaf 0x3a43c86d0d61a630849052)))) (.fork (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x2023e47b8e9)) (.fork (leaf 0x19e27c4888f) (leaf 0x159eac292))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xf15db256)) (leaf 0x1c631c61883))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0xb956b236)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0x1d61ec3582b) (leaf 0x13a8c4)) (leaf 0x1d639c718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 22 5 (by decide))⟩,(up h 103 [104, 101, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 14 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 28 7 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(inc h 11 4 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 25 7 (by decide))⟩,(low h 105 [107, 109, 97, 121, 73, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 18 5 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 2 5 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(up h 53 [61, 21, 117] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1e63ac71863)) (.fork (leaf 0xe21b43282d) (leaf 0x126e46274))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xbd5732e4)) (leaf 0x1101a7))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x10ea1b)) (.fork (leaf 0x11318f) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0xf45e1258)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x1181ed)) (.fork (leaf 0x1ee1dc39867) (leaf 0x14167b284))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xdb5af24a)) (leaf 0x1ee2dc4b837))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xde19c27847)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x10ce12422)) (leaf 0x1ba35462855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1e61ec39863) (leaf 0x13f84e))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x121812)) (leaf 0x15e2ac4782f))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x14620c11803)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x101dfc260)) (leaf 0x1be33c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1f23d4728b5)) (.fork (leaf 0x18622c41803) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xe65c5250)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1de39c678c7)) (leaf 0x14227c48821)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x11762744c)) (leaf 0x1c23746a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(prev h 3 6 (by decide))⟩,(bitC h 18 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(conC h 6 (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(inc h 19 4 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(bitC h 53 1 5 (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 12 3 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(prev h 26 4 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 23 3 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(inc h 15 4 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 29 4 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x108a0f) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xa212423809) (leaf 0xc4d82302)) (leaf 0x1d62b45588b))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x5a034)) (.fork (leaf 0x1aa2644a893) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xfbdf03de)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ee3d479873)) (.fork (leaf 0xf61cc3585b) (leaf 0x146685286))) (.fork (.fork (leaf 0xb215422815) (leaf 0xe05b924c)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1ba3544e895)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x2bb))) (.fork (.fork (leaf 0xde1a433863) (leaf 0x111e1c268)) (leaf 0x3d86f0d81ae34863096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1de3ac5586b)) (.fork (leaf 0xfa1d432855) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x123896)) (leaf 0x1722d452895))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1422741081d)) (.fork (leaf 0x13e2744d893) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xe619431843) (leaf 0x10760740c)) (leaf 0x1e234467891)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x13a2444688b) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xecdd2254)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x10210418821) (leaf 0xb4561234)) (leaf 0x10f1a5)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x11f637270)) (leaf 0x1d639c728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 5 7 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(prev h 21 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 13 6 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 27 7 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 24 7 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 17 3 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 32 [24, 16, 64] (by decide)),(inc h 1 2 (by decide))⟩,(bitC h 17 1 1 (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 31 6 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xe21bc2782f) (leaf 0x13c848))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xc157b2f4)) (leaf 0x1d22a452889))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1a22c448889) (leaf 0x160eba296))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xf85e925a)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1021e434859) (leaf 0x1438d6))) (.fork (.fork (leaf 0xc214426811) (leaf 0xdd5b3364)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xd219c32863)) (.fork (leaf 0x1be2fc5089f) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x1348b8)) (leaf 0x3d06e0d81aa34862054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1161e9)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13866927e))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x122894)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xda1341680d)) (.fork (leaf 0x1422644b889) (leaf 0x1508f0))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x103e003fe)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1f23dc798e7)) (.fork (leaf 0x19226444809) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1298a2)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1ee3cc738e3)) (leaf 0x1ca2a4528a3)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x11b62f26e)) (leaf 0x1fe37c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 4 7 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 20 5 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(prev h 12 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 27 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(bitC h 51 1 4 (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 23 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 30 5 (by decide))⟩,(up h 111 [103, 127, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ee39c53867)) (.fork (leaf 0x1e61dc3a873) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xd216424809) (leaf 0xc8589310)) (leaf 0x1d62ec5588b))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x2102202402803004)) (.fork (leaf 0x16a2744a815) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xfedf63ea)) (leaf 0x1d633c6584b)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1021f43a86d) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xe2dbe37a)) (leaf 0x17e2f45d8ab))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x17a2d4568a5)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x114e2226a)) (leaf 0x1f23646b859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0xf21dc39857) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x124898)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1622bc1882f)) (.fork (leaf 0x17627c4d88b) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xea19431825) (leaf 0x10a60d264)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x112a23)) (.fork (leaf 0x11718d) (leaf 0x149862))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xf05d9256)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0xb8569236)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0x1d61ec35863) (leaf 0x12363f272)) (leaf 0x1e6394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 6 7 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 22 4 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 14 4 (by decide))⟩,(up h 93 [94, 95, 85] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 28 6 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(inc h 25 6 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(conC h 8 (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 18 3 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 2 3 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(up h 53 [49, 61, 117] (by decide)),(inc h 32 7 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1da1b43284d) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x109145) (leaf 0xbf57723a)) (leaf 0x1722a453889))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x2023f4768bd)) (.fork (leaf 0x14224446889) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0x12d82a)) (leaf 0x19e324638c3)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1de3ac738cf)) (.fork (leaf 0x106a0b) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xdc5b1360)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0xbe16c2784b)) (.fork (leaf 0x14227c4d88f) (leaf 0x1568fc))) (.fork (.fork (leaf 0xda19422825) (leaf 0x10de14426)) (leaf 0x3d06e0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x1f23a472869)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x13766727e))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xce595242)) (leaf 0x1de2bc4782f))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x15222414809)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x1021842f821) (leaf 0x102dfe3fa)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ea3945a875)) (.fork (leaf 0x13224444809) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xe75c738c)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0x1ee3cc6b8d3)) (leaf 0x15629451883)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x13783e)) (leaf 0x1c237c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(inc h 4 3 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 12 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(prev h 26 6 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 8 5 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(prev h 23 5 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(prev h 15 6 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 81 [82, 85, 65] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 111 [112, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1ce38c63867)) (.fork (leaf 0x1021c436851) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xb212422809) (leaf 0xc6d8623e)) (leaf 0x1d62ec578ab))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x6a054)) (.fork (leaf 0x16a2744c895) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x12f82e)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x2342681d01e03806c0900a) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x104a07) (leaf 0x147e88288))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x12781e)) (leaf 0x3703e0600b916c2a04c038))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1ee35c5b897)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x113e2026a)) (leaf 0x1b235c6a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x103175) (leaf 0x13be704de))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xd5da4246)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0xde19c17827)) (.fork (leaf 0x1762744d893) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x10960b264)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x109121) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xee5d53a8)) (leaf 0x118a2f))) (.fork (.fork (.fork (leaf 0xc612c21803) (leaf 0xb6565234)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x12163b272)) (leaf 0x1e63ac728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 6 4 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 29, 77] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 92 [91, 96, 84, 76, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 28 4 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(bitC h 57 0 1 (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 10 6 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 25 4 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 4 (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 17 6 (by decide))⟩,(conC h 11 (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 1 6 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(inc h 32 3 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xfe1bc3382f) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xc357f23c)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x87)) (.fork (leaf 0x1a625c49883) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xfadee25c)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x2023c4778d1)) (.fork (leaf 0xfa1ec3985b) (leaf 0x145683286))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xdf5b724c)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x2023e440879)) (.fork (leaf 0x17e27c4b88f) (leaf 0x2b3))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x110e1a268)) (leaf 0x1ee37c6b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1da3ac5586b)) (.fork (leaf 0xfa1d439855) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xd1d9c336)) (leaf 0x3603c0600b115c2b054030))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x13a2540e815)) (.fork (leaf 0x1722644a889) (leaf 0x151872))) (.fork (.fork (leaf 0xce19431823) (leaf 0x105e04406)) (leaf 0x1e2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x19623445883) (leaf 0x14785e))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xeadce252)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xb255d2b8)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x1388c0)) (leaf 0x2023846e8d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 5 4 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 21 3 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 13 4 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 27 5 (by decide))⟩,(up h 107 [111, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 9 5 (by decide))⟩,(low h 88 [87, 86, 84, 96, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(prev h 24 4 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 16 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(prev h 0 5 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 112 [110, 104, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1d239c728c9)) (.fork (leaf 0x1e61d439863) (leaf 0x13466127c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xca58d240)) (leaf 0x15a2944682d))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xffdf83ee)) (leaf 0x1a233c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1021fc2f83f) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xe45c124e)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x1da3ac568ab)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x13683c)) (leaf 0x1b235464859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0x1fa3b4758e5)) (.fork (leaf 0xfe1dc39857) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xd95ab248)) (leaf 0x1ee2e45b897))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xba15426845)) (.fork (leaf 0x1422744681d) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x133836)) (leaf 0x1ba354698c5)))) (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x2023e47b8b9)) (.fork (leaf 0x19e27c4788b) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xf25dd256)) (leaf 0x1c632c61883))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0xba56d236)) (leaf 0x16e2bc53827)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x125643274)) (leaf 0x1e639c718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 7 4 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 22 6 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(inc h 14 7 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(inc h 11 6 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 106 [105, 110, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 18 7 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 2 7 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 33 4 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7446ab42e599560b9465644738a96248a238cc7d192511be67581cf19d911b66bb846c83b307646c0446d83b235fa235c83d10762502231c46108a9110e34a868e886b237c37389168863159c291442f88c21142216c5dd038110ae18a893088530adc4c182b887af34941eb8d26884f35ac2348d6c83b335ec0ec8d7c881f1de4207441d91c62502207c777037505f60be8924880b05740b381c087430e7c4c183a082ff045420c817e87ff0f1c4c483c8877f076424e43a988a224d21c9c93307360e8c03583d3037d0e364748688870704541e0437d926a230445743678392176431085d286c30b8c16f81be82ef05dc49243558ea6271c3ab43538ffe20040dd435186b6115a1a6c7ab06990d3e498832d06290d363d781c086971214243868a86931db43b881ba867f24b4490833b067206e40fb82608677248419c833780ee033a199c931048e08d2197c921067201f40674327850e0a340df431f9b3a36b2118c23117ed0c261188bf4860708c45f9430184622fc217cc23117dd07960f28b0c85e7079458542eb83ca2c2216dc1e5160d0b260f28b0483d707ac57f42c783d62bf2160c1eb15f50ab60f58af8855707ac57b41ef83de2b82154c1ef15bd0a960f78adc854707bc56d42a183de2b6214dc00b15a10a2e1128a7e84eb089453e426f844a29ea12ec22514f109660f68a5c8413082452642418412292a105c20b147d08a61058a3c83d328bc11481e9144108fe1148a1c8473246c2754237865e24c211ac325062908ce2e185c5128108c65f5800117d905ce0b98924845f01dc039422d900620140dd4227925a09840168268841b295452b82078a6e249a0f7cad503922b5a0f5caf315ea045e2ff81171249079e571896b15c9079658081cd1605078e2b9892a83c32b0c5608a9912ce2a6a005c00b155e2afa005c22d03ca0894540820f14e60834531820914a6081c0f181e703d607bc0f0800b1b5636a44f1400b801627c20f0c1e113fd07be0f78a0883d707ac50b41e783ce289a0f1c1e3146d081e1038a4483cb089410781ed0412082c54a8a97150a29fc5378a7114ce297c5268a3f044e07a40f28a1f1442286c50781191419089e5178227145508b6112820f03da2aac5568a99153608ac5488a7f14e2297452a895f14ad08ae54d8a991506259454242298452282c0e18a0c8453079450742278b32248a112ca75039629da107c1ed041a29820f6c20f044a07b40f481e5146228cc5158a1f1442286c5078105141908961058a40841f0824527420d841a082c1038a42841b0824528420b9472000c51d4209948e071c524420783c607b451a41e383ce078c51241e783d6079c50a41eb83de07ac50341ef83de081c6d48da713c1081e00589ee83df07844fe41ed83c607a451141e383ce078c50941e783d6079c50241eb83d607b46d38da513bd07b600589ec83d707844fd41e983c6079450841e383ce078c50141e783ce07a46d28da313b907a600589ea83cf07844fc41e583c628040f281e71b42367c4ec41e78016279a0f2c1e113e9078e0f181e51b4636844ed41e5801627a20f1c9f703c324744f9400b92322792004c0091346002a0edc0091342002a0ecc009133e002a0e8c009133a002a0e7c009132a002a003c00912fa002a002c00512a2001a0e6c005129e001a0e5c005129a001a001c0051296001a000c0011292000a0e4c001128e000a0e3c001128a000a0e1c0011286000a0e0c91f123624f20dfc91d123224ea0ddc91b123e24e20dcc919123a24da0dbc8a1001506d63f2800a83671f8c00541b18fba002a0d5c72f000d069e395800683471ca400341a18e4e001a0cfc725000d0676380800283371bfc001418f8dfa000a0c6c6fb0005062e37c800282db1bd4001416b8c32001a0b4c617000d059e30a800682cb183c003415f8c1a001a0aec561000d056e2af800682b3157400341478ab2001a0a1c557000d05062aa8006824f148400141258a3e000a091c51d0005048628a8006823f1434003411d8a16001a08dc4e10005046626e8002820b136c0014103800e13640024101800e135c00240f3800e135400240f1800e134400240ef800e133c00240ed8006133400040eb8006132c00040d98006132400040cb8006131c00040c98006131400040c38006130c00040bf897a002205cc4b9001102ce2598008816312c400440af892a0022053c491001102962188008814710b400440a18852002204fc355001102761a68008813708dc0024099846a001204bc233000902561188004812708bc0024091845a0012043c22b0009021611480048107089c0024081844a001203fc1ed000101e60f3800880e3078c004406f83c20022036c125000901ae090800480d30474002406782360012031c0f300010186078800080bf028c002405d8142001202dc09f0009016604e800480af026c002405581320012029c095000901460498004809f01c4000404d80d60002025c063000901060308004805f017c002402d80ba0012015c059000900a602b8004804f0154002402580a60012011c02b000100860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080150005004600080130005003e000801100050036000800f0005) (q (ReplayFast.packedGroup 6 0xb042798c0e8583142460e42ad8a0e30aa118c231055a14845ed42ad800e2fa2151c309054614845ec42a3800e2f9a12ec30304ba14845eb425d800e2f92120c301048214845ea4241800e2f8a11fc23f05d6082c57582c0847f13d458b422984520b6c15682a315d108a627a8b14841b0974277820d048208a411f850a89bf178c493423799aa08dc669425f8fb2248a068c6930d2e1a6434a84df0e2a070427d875309ae1382067c92d124200fc06880cf04be256c265444d926a120c22643a3917e24cc46282030745146e241851a81eb07241af80f901e910be2178934874324cc1ea83a083e300040fc835d03e101ce0e3807700e500260048916886b002421a45d1926a22fc3fa88ae8a4f19640c98ac3158217042dd852701be24822e7c2d513120b5a028c05b00a20b4a029c05300be0b4a2e6c9270cea26a4339445188a224d20a0c1411245171632989248b87113449a445588aa24d22dcc671124d16de33789268b5f000438145ad903624ca25dc0050e61076e0ed84ba81a7034c490431b863624c22d5c319126116a618b89308b4f1afc49545a58d7a24aa2d1c00103e10e6e1cd89328b43072407a4357839e0d5a2cbc1c700e50336066892081af035c4904593819e2482130c0d11241035606a8920838709844964031838600c20bcc1791249164612f892c88670e8c4994399873224ca1cfc39f12650e761ce89328253073409441d183a210ca0bac1751249019600180648b1b07242e9426984d224b2133c2671259098e131892c8b1720744994589903e24ca2c3c8211265161645989348b07002448b4581915a24d22bfc6c1125515f633689268af7205c4994579916224d22b9c8af1269113e22789348adb16ac4914523838e148a2b4c5af1245159e2d289228acb16b449145638b4e248a2b0c6c3125513062d4892287b31aec49542a580121302137c3d907be24fa105c2a504de2b2c56681e10ac209bc56581e115822b0c56685bb15622ad454f820b1506078c542456192422abc55a8a9f04162a0c54280ad815a24c2137caaf04dd124665584911959157e49586bd13821afa2aec93511ce13122adc48b022a083a2acc925021206040be45579686195c5a2455586c20af22a9c365037105fe025802902fd154602081be8a17142c516426f84de2ae2213c4271ae1153e2138d6e841b083452c44ef89de29a22a6c92d007a012c131454b848e092c44a886e8a7f249c2998539924e1a5c338453790f621fc20e428f98b60a3c62e4531972a1a6c5cb452f99561ec46564091925a098404882628a4f19740ca81c1000a06fa290cbd104ea2f3a28fcba3172a2e5c4bd431392620c4c4b1831a84cb0994496451d8dca1aea28dc2210795146608a83c88a2f24b428ac26912aa0992281c5031245144e44084da8a230c9415d450f924e24d445886770ce105ee0bd89248a1b0c5c4c6831289e32254272c4af10dd12f6499820308c20e6a1c6c54907190a6e48384f084eb24ac374892284b315242d2422b924a17f424d42258c6a18dc0dd420f884212f20f7c1c309c907b6318862b037507ae4938675137619c20f3c5db0cd9079617082dd127d002e0f3850d03ca07ac1048af103de09d412c800b03da083c1128ad115a608ac14d8a8515062b0c5608a5514ae02d42bd892085372974538829b150a2b0c533858d12450a6e53f8a6d14fa2a4c5538aaf1575096612c8a8d0536078455142758536078413a8aa7157a002c569450d89ea2c6a0f3cb2d165614340f38b1c8a1b082457682c705e60aa627a8b1884130aa4286826f157a082413a8aa88a1b2b3c1378aaf157109be1048aa5154608ac105c1e9151108260f48259151d07a6137850d0a1e0824105850b03d1143e1068a5a8a1b13bc535450b924628a42818a2a800f2f740038bde8a13305c0028c188a0f24b46128c27049624c2282c92319be1f6467044f9925a35042098d42884f109c6b684b51ad5109e499842689ef36340ed8d8e851736540048d9684eb0964549828b09de083c537425984ea13dc106825889ef13bc536420d94aa295c106807d124113d6587892b0c722c42279cc0b04463022277ca6508e6299a276cc5518d231ac62d8c5d189e264c62344eb83ee0aea274c1c1039606fa273c935117e22ca271c0db037d1376000824309b913863b3894089bf1d3c3ac84fb09ae07043af894089af1d7426b44dd83f207c226dc875139221c226cc673124d135e3b181c089ab12dc26844d3926606ac0d0881a853b0a7449644d18e6e10aa267c927118219ba266cd2507ba349a0afc9250936057c32944cb853e0a540df44c9924a1bac2fb849a898f02340df44c5926a22b44e688b288a7114c49a44c38dca169225fc93511ca1fe4456408585a2021416a44bd84420f0225cc7f10fe606ea25bc931065a24b225ac8cf124d12ce2da81c089631b343688921007e0342257c7330e6a06ea256c3d307aa06fa0a1c9230b52050c2d244ab903224ca254cd251086349a24ec7bf0f8a07021d0c0fd0741126e3288924893324cc1ea80fd073d125e10c83d3092b0f2c4b783c4892724ac37086be89231ee43da81c0891f25b40bc4487881e22b2240c7fd0ff606ea23fcb4916b911f64d285ae88c70d6c231441d91b610720acc92502fa25bc0bb4141828205642d544759aaa) (ReplayFast.packedGroup 6 0x15e23dccb6b16e51a7e5ca869f172d1276655849d1959059634581650d11002644980088f6f087c1e047b58846249223dc47b07a20f123d9c753138a1d523d8c4fb0ea51ebe6418c8a8f5b2d0c32c8b448f5734541eb864d1a3a34b43c2477f87a21dfa3d4cb950d4e2e5a1c6c8e90a920e340b2868a8f4b097c1aa84fb12451e3631f86410c86332c32283030f191e76349879c8e4f1a5439347a380fa14d42c947a195862b0406f80e5037d1e7e2c681ba82d305a426c4191832207423cec69912811e5e6518cb88f2b01d42cb479397f208145fd404980921b023c8c07b09591e3e194842a8f1b193467f87851a1a1e2668e8d2c85fb0bf40df47879a96108c6a647858caa14140ec85ff055211b4179477f879e24fa3b4c69703811d9e49885a9131e10aa3b2cb7317111d8e29685228ebf1a5c345475d879e10541e445418d2e1504345475b92461f4c49185490a02159a3abc4ab02d2161a39dc5f30d2a1a320adc57d02b6136239bc7690eca2502379c3550de51cc605480ab0371016602e805901a91cbe445887b10ed1cb64968403007e070a395c0a9015619f2394c6d302f51c9e2fa868c8e4b224c2c14723830213a2390c92100720394130470f829e25a40aa470d84020b7c15d470781221c0e339814e8e0303a4073893e8c5b18b431481ba8dff04cc0dc46fd88e6159a37dc7070e1e16ba311c1430982048436b461f8c46187c0dd46f986be0d740dc4375900e0dd449a46f78256168237ac62f112a21ba379c1150916156c3ab87530446108c1e0415d84c626041334147828e05742b644438bea110a0d3c589034e12aa378c5df0b6d1bbe36586250d891ba629e86970dbb1a3c4de868a8daf20fc42081c0840f081c49046d584ea169a247c925091e05da2a9c3630aa51b4e0ee81df127d1b26354867300f610a2361c1f70b451b0601a80ab025a00c235fc21f0b45118e23189348d7b03f40a946bb80c601842e146b58da21b3449080a906751ace0cc819703711ac6496803709691abe13a83d88d5b1b7436385a68d5306040c283608d4b04c41ec46a383ae169a350c1f9037203e41b481970d03043c2d0467d86e60dc40dc4675829625cc0a64673830206140df44b5925a080c20681c288d312d423489328ce300f40c281508a271894289466f81ee06fa336c5750a4519ae1288253037119a63fa87f70375199e38c85ae8c8332e4172461d92561874365857e8c77190431d857e81af248406b895d04c1198649080df00f6034a32fcd071a35196e6838d16860333ec66b83008caf32c46614605990e32822f5cc87193517a66308c748bcf001c62545e5986e312a283cc3718a10be617c85068bc72e6c5d745dd97362ed22ecc4f51709174e5b78b848a532dbc5c542c985922d72290cb2116750a861508b348a132c8459a44f389e617ac64444f3855a17a463b42ad848214846314241800e1424626400789e609041568007180113ce2798c388483142c12085e7178d142e28585e51761142e27c85e3173913e627a85dd170d13d627a85d916e113d6164850b16bd0b2615584f516950aae15082c9166d08be0e3822e85430aac1508b2289d30a7c3b0876b052a13a227bc92b0c5a1b942bb86ba88eb18a43f681c90bf2176c2e944318ef214a40e38545086107a60f48604845307a455a822909f22b22155c1e9055613dc55b442788ea109a2f6c5ed084d180623a86008cab17b430046539a4634ca328cd231a6119366908d308c93340468946459a023442321cccf061118fe6548cbe8c73329c65f4631995232f2313cca71979188663e8c948c37315c636461998b231b230bcc5718dd185662c8c6e8c270bac6214231977608c2308cbbd0461183e5c98ba68c1b2e445d3460b97262ea2304cb6716f9002e0058b568c0f002c5aa4605956a0aaa0f4c60503d22a2a302ca8715410a2e6c2828a85e7360c14542c79b0a3622154cd831b1108261048b3e847f082459e400b8412002c5a0420b847e2c92104c60505520bcc163820b04122bba302c23f1651180e11f8b268517361c14541d99af20762213cd69084d18066b384268a9f35942a745ff9ac6153a23acd3f08e917b669e847489df34ec27745059a7213ba270cd3709c10c2666e83088607336c181446f99b211bc2828ce488df11bc67845eb98e617a662f8521989214262798c3485d7301c17542db980a0b6a160cc030581141e5ff82ac89e7001c283850917fa13cc60645098a12306a283c507185108c65e6823085472f2c151425d9792097217ccbc50481001e2f382f9000e2f0c2908bd2800f001c5f045e7975a17965cc85e3970617765b685d996b6142e5a384f596660b261508b1e85572b1c11442a189f213d416482ab15ce2b1415044f589ea2c4a27ccab309ef2a1c54e420d9436083218fca1904190a2e18f828b09ee364a145c28b1b350c7e18f84f909ee364227cc28b1b3111d623a8d5309f2352223ac4751ab913be2778d5109f2351a277c4751ab513862708d4f09f23512270c4751ab10c26184850519d10c262378cf486070c0c2828ce6860711bc679430186021414671430188de33ba175c2eb060213cc60a43018a12308a175c50718610b6e16d82eb09e6304a175c50918410b6e2838c2e85830b0416d84f318210b6e2848c1e8583141c61642ad855a))) (q (ReplayFast.packedGroup 6 0x14b43364519890a14620f1c0ed03c5145628a892c843b0dc410e4245848a0db444248e38ec2132c3b587868fbf349469384cd11c51f463e887de89bb0d7410f84dc921f020c04c83c282bb0574496452185f21482486c8c10af1242e2d181b89213332c181437d926a20141be49078a02126a203c90712650f3e4998407079e10ca406c9350ede230440649038ede240a483c6d70bbe16b2482c5db0b19240e11683679182233a0f1c0d901920d9a056c0ad03c62482301c6030c8923fe47d88ff127d219615582c908fe0624597446f90ca331c237484d909a349a413c01f003a1e8449088311245206e4998d031a12347c329865503b2206c23685ff104e1412480c6e1124523fe62d829d18b923f625c87090b5d23ee62e8c5b053224b232bcc5b13263172180c657060123e631a87fd10dd23de0aa895702a523d649583d9136615fa424c8491241092e125892c91e71dfc06e80e309591a7e04b81be84772dfc2988b89173d021e1e08087079108760fb823b0439147e5d2851f16fe2e2234ec69d0d3e0702471c3e3127d1a9e5ca86a7172d2386496826512fe098a016c02d008203323e4c8c10f911536048854d037d237665c88c79a5a332c68e83030da3218c68641338d961b4409988c691b325fc15b48d588320f02469c4190791080610088c891a324cc26f857a919f23a445a4205840a24b207dc0f901f616b2464c2bb12ba0ad23e4c8c904061f2449948cb839e2502464c339057522e63708688840f22e4499407d80fa081a463c403116523164098003037d230e46088b4917316b44dc8586916f000c17781be916700fc0a648b182220f02457c06b0789145604980970a291c7638e85ae81ab227c0ad403b924200ec19c80d4914f229c49548938fd2224a456c55f0b4e09d40be48a78dbe1872451c92701f603e445148a592421b4401c8260914715f445f8932914303fc0a8489f8d961b440a7489d81fa0f541d240ff81fe137c49943339262129c199489391ca103c45a488b988e319c2d9cc330bc91606473858080af164c02b8260832b2d0c5a28193032a06fa259c5b3096501a60a68069029d221e49184c113561592442c21f0d85220e04d81be90fb023c03948019a2a193432a81d91a3a34b428285ff08da206a3eecaaf03c11e36492810b030205e23c3c1cd03810c5e498831913220c5a3c2c20512590c7e3c2831f0fb91e16499831f1a3e194c41387848ac315ac2b04237863e08dc4008c6b18f631943c6420b8f0e2cc44928b1d0312082c59c8b4c8f570c7c3d54643863e1e122f6c31f0bd9180e11b86428603200411b830089c30c7c270446f846e11ba17cc7870c0508363c982f8800f1e1c3c9820d000e3142160c79305810b6e3c982da8c271e4c309423f8f0e08fa43cc787041508263c3820889e708343c9878709e6326a120c7870f26083412045e7841a1e1c3c985e68bb31e1c10685d889f31e1c10684f8855b08343c38793055a31d2150c20d0f0e0a82285c787041a142a164c787041a0b22155c787041a0aaa0f0c787041a078227ac787041a13d45c546098016182232ac31f0ca9109e18f84268c030c7c30044ef863e13ba282c31f0a09192640086488c8b20043224303846e0c0a184c23719a20c22432c80119f9218e4008cfe90b315bc2b881ba90af15bc2b8822c90ab044c2d0484b8d9a212a27bc92b09ee1b9431781bb0aea0f62429c203064a0aca28ec51d12551aae43d887f12811a9e35586a70381212e372862f0d89212606a895301a5211e3b98775037521161748093037d10a61b084289087316c2748c5c908321ac2d242f18a0222643a742e985d20bc449f428d925a0a3401d82669073090c12481b8862f24c41948316906f239c2fe868c906b0ca4214450d8a1a24c2418cac30b762b02114cc8305ca08a2414c7e90dae1622413cd2d1a5e12a468a8d18904b34944098d26863324c419483188fb70c7c68f87db0ca61804282882383b217fc236881a90430894437481f9262091c1968314903b0d1416846078d96249a005c7870c0e002c0c48b2e801708fc005480199ee0dd467c478795c61e1c57180ff15c91e1e49984df15c90c7e6a6878710010836496831f008608323c9c793125908de11b892c9037362c1454819824e04942b34817926a120c231481390a621440e046bd83021af2386c7c10e1a06fa408c8e70ff222d2211c423083221da3c7c221068a0b621b3c1bb090217ec1b341198f1e24c2082c119020a159a08ec56d023a159a406c93511d215e23afc53d0ebd00ce01980450061201e20c83fc8013238c0044801912a2492378c9270d2a1bc23ffc9270d2a177c26c44d3926613ec27f81c10376176c26947f783f608723cac8950a021d3a0b3c57d02ce16e210ec21d0b4516fe01b80308117022c3ca45bd8b7e16f44a047f5868a0c4a3f2c3c10792086403681be8f1b31e46488ca30f191f8e47387268fc3121422b408981121e523efc8e100111f7668f86530f0a1f6e1eb8d2c8e0b1c142d7469d972a1a745cb47d98aae2cc428447cb88ce076a114cc8b193e32d20f4c9270b6e26dc2dc41e183d2078411447c9917e249a3e3c07b0ce51f0e69288531a4d00ae069802b0b251f0603d82e3085106265a1818916890bd665582f519591ef60df867300721c3a3ddc48d0906) (q (ReplayFast.packedGroup 6 0x249c366856112450fa61f4892489df1c243f8866687eb1c2433343ef8c9a1b4427743e987d20fbc1f983f507e2201a3eac2f5037e0bbe65582ef1959160e3ea85829417140c0be44ef9a3a34246968d1909de180245bccab195a0bd445b849c93bf24cc07880f30bbe20a237fc9330e161bfa32ec7090e3616ba0cfc19f1381196632c865d03811e963b587a48bcf179c2f449c18eaa26943ac495f8ec20702432c30105c917fe2ff846c8fbb116422e893e8f5727043ee431f93be0bac18f87ab12bd206e5ac89c110c908c663889df046120064ef881a8fb7277c400479393be1f6a11bcc7113be08da321c9df0c8517a663885e8800f2d644e08793000d1886638862088e331c423844f398e227045ac879309e509064e08b590481179e4e08b590bcd17664e08b590bb113e64e08b5909f10ab64e08c7116b20ab2150c9c10541142e4e08b590a150b264e08b5905910aae4e082aa83c327040f0447f96b211fa27acb59138213d2005cb5900162d945be41d993be0762236c9df08d928266388c78940f2d645b14a0596b22d82501cc7118f5280625788fc8967248c37084b308fb11f42b649ff8fa613fc3a7495b83d6256a4fec93508b211dc22a49fb88c20ebe21983af08a925e649a845512f2113a3b4c6950ed1256e2dc85cd08d2256a4fcc0ff0af91e563e9879487370e6c053839e8e5b24b4196872c90472d6463889c1048217a44f082ac8c03277c300882293ef0f940e5881291a303fc2d689d311a127d6209814e916724b42098881116527ce24588d48b8b249428088950b8927c62ee825c93df00fc4f3455d8ff215724f6c935117e15ca4f5c4130b1127a64c5859093cf03e44f2c40d02991bbe37086ee80db01b40358154820f041c07b85a093c724b4206859093c3195c62349df9ae612346ba460996b22d8c304451f971e147a0b5c9350ff216120b4c16b02d12776056892309aa15ac49046338c6604c449244058afa10142dc468181f21a024edc93508c2113a4ecc935091226de49a89b70b8500be01781be907f1b4468e46ff926620fc2c34135826a1bfa4eac5e513a3178c10649619266080c230843285af0b5c4b082d893970d8415e49c9924201ec19c8848938f24c42d589910b51271641387a10ce603f40a849c38fba270654180ad150925965ba8b8912c926fe3da8c52937b06e44dcc08f05a126de4cc8452916319f411088b08f7f18d42c6478785de1efc3c349b38082035a2afc92b0d9a157a4d8c2230ea926b662d84cb18b926ae63484ed18b631744b38c3b0ec21a9c4d4c25d173e2eca4d3cc5b11c631724d1c0f9107126862378d08897b24cc1ad84bc923b140c13e874e8a7324cc07e83d50731059e29c8166854703e41cd405b8566016c15d4113822603d212ec79304b908c63c9860b171e08c45d18613176e186c15184710f6a189c629860318d2193463d891d0c8508363c9820c933f1e4c15146118f2618424cec793046109063c982408bcf1e4c2f342ad8f260ab24cbc93308c20d6c219499585a20b4c1a381e4932706fc1b081fd0571263e2458989811a0b4a3c3c787037d104e209892c8a4701f429149878d2a070434b42118422168a4c2c7f9111e21da3e3c2bb056e07f43e3498188b6117c49740678442146c03383c081af248401c80d692ff05ac0e0497d835e06b40b9497b822a0f3202ac2d900aa0b424bbc483091a16124b8c56b0d9a1b124b7c0ed01b22494280849a92db1fcc48247b99746147c29887b892d71fcc28943e587ca0f9c0df415f924a1404372815e92cf316c3b58c5c92cb2e845b485d292bf340c68448c587ce23123adc75b0dd6248a4aec3b31a29256e07f839a92ab01f42db48c587ca23124a8c5450acd253e0eb857c91ab045446a48af821a22ba4a6c6d907d221d24a5c46908c216123c9cbc103ae2efa104c7930412252459c420984122d424a4cb43168a2cc44bb8b2e928f249c45f857c8f3f19a43cf4945924e230429a80ff0d9a15f24a1c5c10b8e07024a0c56b124510de23484370b0924f631788f492771fbc49949398a92047219bc92103721cc419b42138426168a02fc07b019a017c15c4383890a0e0a49bc5750aee06ea497c187030624fa295c52b0a4524a643b89bf10dd247e10784210442265c1e14227925a0c941018226923b323c6968ca31a3a32e448486d0922f24c41a2891692372c742908b4d169e06245978508922f24c411e891691db23b42c1416782ce070224dc92503da126a115c9250a0208aa48cc2250dc215ac362452f996a32dc2978c970bd5245e192831a922b211c47e422b924a1bac11544ef9a5213ba489cc65051e222a307c6e107b1182e307860b172a2e5c5c6897b16fd218e49988bf09551ca610d834505a11c8e2ba85770459192605685a489bf178426f85df0e460542322c92505c20b74354872886130c2432442c18612191212ec25d058108fe11f8b508f2708245a9464990c61922175c8631a1d0b6e16d879305d6311244dc2db18811ed616d8c3e8607333418146d991361ed20ebc9270db2075c490440781e2101a47ec0eb11f91e160768803095e1e142d74829905224ca425c56b10951fde12687f686cf1dbc1b348a58d9a22923e4c4690f91158649586e50ac124464988345047a16aa3d2c3450f491ab6356892a8cdb) (ReplayFast.packedGroup 6 0x249c41740cf926a283c1be88c10f76200c3fc83750fde24cc206850f1242295c067803f126610343178633044a24940e3841f092e20e44f780f903aa0e7c1cd8151076229a2067c923125a1fbc499840d1242295c125832d007e164413683750932137436c872302be0cc406785a4928b12c42bf43318c921cc40eb83308a1f24d44938a0f0fde0dd4499840d118215e440185350d9a215c4ad89450d8a143a4a2c2250ec619fa0c6c4cb1381057e492815f0a022874274818d0ea920be4968933081a295c125832d007e09b424c86d914de248c33cc92d081a164424186e112e219e4067857e8cf324944b7815f0a0213a433c8754819f24b4206859103ae12c402b80cf008227040df882f092d19e60c68a1c8ccf24ac49086670cf11ec62b5851c8cf3249c36689230ad61692333c92b124224b43a98933081a19e4495862f124a108462389c3148230cc58e8879041218245038b6916ee182c48d8a0516e6147c3088613124e248436685350ea624b4499840d154e34d45bf823b0a62174c5dc866712b617744cf895d0d2e1a5412e87b512be30ec629861b18d2313c5018c650c42282466089991ac2251425e4679924e1b3429a8933154e256c33c89230ad6296a3b5c9a30ce11d4e493892b155624b401f86d90ed61b644958931125a2aac01f8ab309061d4c491476b94a221d439987f3151a248a3a9c62f124a18dc31a8633124e24b401f832d119a2aa454687330fe223f437d88770e5e088c209887f0b221d4c496803f065a104c2c88a57124e23340eb889f116601a407f804b04be0c343d180cf0f6216da3a9c53f0ffe070427d876b0ea6097c3eb87cf05b201543ce809709b219cc4504ab3925a0cb4210826d124a104c31784db0fe61fc450e8922955724ac5554a018c6e28041124aad902a202c43b4aa99552249a555c9271242248c554c6e10ad6296a489c935045a283a3d4cc651226210c10687a90bc528d66828c971922328c32089090da218fc3018933146a1e4c4ae8d09073a11bc22e8a2508b223ec2f44a918efe2a42553c37506b6283a552cb69124e17a44118c5b18ba259c3b086a6954730ec5394aa18a622e7a135c32d04d52a7e4928b310312208a025c04b05b12a764988a99864a16aa54bc4970f792a560dc8a63907216fa33dc6271946298a267c67b099d28ae1108a2a9527013441c47b18f621da24b7c9250dd625ba548c7dd0739299623f8a6516891eb65a18b450f5a064c4214a4795862b0452387a0951f109c27081d90a9e0b1c236828a933324cc68283d7146925a61a0893e873b0e744994433829e22844cc439d886625a41ce42ad986624b42f482ad18b631745618ac1104e17044714a8d950e2a2e1128a88866304ac4f741db8816117419881d503b52a2649b860e950f150c3364a858dd21c9c0e04a65963a2992541c70f14fe23344994a81800a250a53fc70f02aa03fc2554a138e2a284a418ca9912422c744918aaf1062206a340c12b0d012916026859290eb21d45228a5094fb1c6c1124a218306288253dc56b124529e63ce87cf01a129de2578a50832b1d8414a820d032a28e42f1499983ae15f21ccc39f13320e624afcc5b18ba259c4af4a75924a2cc40c484f894832c744928b3103122902445ca090cae222a539cc4f149129c656180e9158129be4808a6d815a0f62535c0ad07b129a6339892f068201524b7c5f712dd279601f89e48357079416c419f8356067a533c0e111e5299623f881b0a4f149c5a14a639972180c48486d10fb52986498832d0e560c5252fcbb7133d297669283e51a4d296e36685a694b30bac4004a57925a00fc5084a55844a12e443a404b80aa012c34f4a53969a2812136c26d0385294643989d310dd293e25c81ed10e924ee209840d127621d2526c8390d7d292e1f388429487092c5214a4998ca2822523c1cd128509b61368590846708cc36b4a458496104c521ca1112612906284847e88ef19cc23b892e8feb1fd4498424b849624c251fcc8b141226b46324a3d8ce623da51dc47f16e928e623f85d2898f0d8426345f9995632b417a85f88abb157449a49d58a9e11b23e2c9d50bd11e1e2f1820d0bca269c2f445f98f8a1e1a24dc733124a12bc2fc849a8cb3174c4e8419596862d140ca81cb0cb128de64b8b8d0f722edc4cf87b517122e7c30c8c53176631a412e8a03187618846278236927b1b7c49e4a35992e324451744c785b20b5410a84c694672ecc12e4a3185b201544414a2f994618fc3208603121219343688d1d1a5a28b6282860084d309a449645a38436168a515c055064d28a607f815484d309a44ab826688ef11dc02a450b8a1608323c4c7890c850c5618a893087e70fa449083f30e5a24c2513cd2513ee349a512cc8d193e0b9465a4a23842206e222cc4590fba24bc510c1d3029d17c62fd890483df24dc0dd84ff03dd17562ea85f10f7d1a060cb8680902323044084a1f8d96249a50ec9370a39286e0dd8a198a8a19b250bc7f911ca230a50ac5e50bd1284e3b089c0942324b419681c2941f24d4460857293ff12bc4ff469b972a1a6c5cb4a0d925618942d249f992461f4c2a4856c92db316c39b8c5c8e231c44382466788660e7c23489f88c5714d40f3c8cd03cd0fa61f4892a8a8f18ac2fb896c89df12bc277452b8a8e14aa1f4c3e90c5e)))) (q (q (ReplayFast.packedGroup 6 0x18bc4918aaf045625bc2e281e10a120fa469a81ed1ac2299454d828b175630cc493853116fe2c7443c820916d22ddc5c68ba3165e2ce40f08509140a2dcc11d899f0f6a002c3068613188e314c30a85d313e230ec2768621189e325c4928659032a179450e8ca30c7e19044848309063e11bc51282ad0a4e1eb2532c9250c5e15821f4c3e90e5a248242cc859133127ee3b6875a8c5b2494495893507e61dd43b9862d0db2248c264c9250a021324504495b865a2442272c18b0e9d07b63ba8773115607b427245f396e608ea1f9c92507e624ac49e85f312410fce1f9880d124d1ece38c87948d1f24cc1ad89fa8cb32dfc32c43f387e6028a29ec53d0d1d0a2e4918aaf14c907660ec828a8be717cc1908933081a24b22f9c93112562494190893307e60d6c4938a57125a08f405185f30932092c36c832d007e164427487b30a02248a089c1970225254629a86cd12b517ce36f85f28eb7249449185010fa625443ad84c9126d2b4635e87bc959f150c2b342f18e3e1f4c1784acd816a0d5a135c40304d52b2e4f8853092a31b94314862d126e2542135c03f04d52b26056875a958f088c4e089228e77226c62945f38be61a5439d41b18362159a4d7c9af0d1d0c861f983208b9b1da42e64ac58a6a1b342be4abf8a522a82534c53f14d12af603481be95771c2438e472d925a091c3964ab9914215f20cacc33125a292412e8c5b18ba06542f249b9891226e2544c90915111cee34789af0e752ade11d8a32956b2b0c4a18ac0820b248c2a487d3020a07ba1ddc3bb076e170a227c99b089d18ae49386cd0c55027e04f893e87eb1fc41fa45618d9a1582559c92718b631744b3825709be1da444f85cc954b0784284465b98d2281a179c7c310850aa66858d191a5e141421382a90cb60bca3d6cc33125a2c742f487ad15492a3601f832d0b250c8605186d9151a24b401f892b0642249c50c89229557248c4a1876909f6158a554c7690b6d2a66561870115810c861908874951b248436c80a3124624ac49386cd0a6a28640f38a8c95231fcc2eb85ef0f7d2a3e24185c28d4f292412e89670bca1a9c4e84a8d864229da544c46f063d19664938b690a6219620cdc3f103352a066858d191a5e141421381d90516196e4ea84e11a5234ac1eb8d030cb529a63ff81c0945f28745174a5b952224ca51ac223092923be47785828e4b02b42d54679924602b428e456f91de1c920cdc92b0db2028c05f892d0ade248401f8927033618d4319862f124a108420a8931093e0cb44918a19044a0c842578719126627041ad840d13c60a5414f82990932295c0df84590622015c51a839c8337249c496856f124200fc49586d9014624c40cd8923143221d4499840d148621bc490892d1266103452b8311007e290c1ad8499065a19e251ac1d30efd21d652888750e6a12e2439cd0304ba28746518cb912121b4468e88010ca611bc32a8cb503b2327c1458c8d0bfe17a42828c5d12ce13be696826d853e289a0cdc92d065a00fc36c842104da2494209840d0fee21cc499819b0fe6268c49143218c6a13bc112409d925a0c842d5809d04d115be493815f124514ae2b7852a885f24cc2174a2d9a5a280e69288c51a4d245610e833b037110be241842e91630bac4008d1d07ae34b43298a2c8f8f0ce43e3401180220034458405f9242017a308c0cb01da24522eac7fd0ba90b6e30882da933b267416d46138c22184a163c99d0c2507660ec82c68553076415446219406188250eca031921281e5018c8e847f08fc50342098412281a4cfcbb9133d28165a78a0488b3117422c449b911e126a504ca89125527fe544892a93472874495491b923624c211ac2351261033e06789308f631ec4495499994b624aa32ec7eb0cb90fd63b683f4880f03cc20348fd819623f23c2c0eb0f091fb61ac812f0802201a0afc15f12551a061b4868083b7127c0ed45f18fda17c2468c8d1126525360fa82108fef104c4a6435d86ba1fda4b8c6d110010e661cc89328ccf18bc33345fb8bf622e24aecac315822a043d0491b86521d9a480c9010b4d22e62a488b8905f075c2d241e783ce249a3d5c197033220e23d4c6e102391e26096812b03711d4e5d58a328dd703fc47b46678dbe0f62304cb9f13e1178e54c89308bbb1c7c4ff454f8c9a1e2223fc47f0a51143e3688d091a3a34646968d290a0a2a3a236c7e712650e7e47885490dd617f4344439b82a6254c0a8420b841628121bec91b14090cc62bf89b50b4909766338a08841b087c0dc415f8ad61b8452d40cf847a1fd2051c92d126224ac49380cf125a24c449589270db21d4c4998aa7081a199c52b824b02be24b43a98933081a24c43338a57124e24ac55384dd0c5e249449180a30d021cc441c808f0332165c03b40a398662c7443c82090c12281c5b48b770c1624ac317820b140a2dcc28f86110c26249c11d8bb9133e1ed4496875312661034333803f12620cb41368c4718a618542988b7f0b22028c49389230dc215ac52d40a38f5629042e985dd04ba30ec2768a030c42313c54d8925083e0624598863301462a9c24c83d71a0a325c69a8cc11756178c3d4820d141217946488a351946358431f86411022180c4848d150c9a1b4468e8d2d0a0a109c0ec82c7051611b42a784e11a523464684846f144a2abc156415f90de) (q (ReplayFast.packedGroup 6 0x16142dc867711e9012e0ca8421009501d6209840d08da21da025c927017e1b6449580d907e201d455688cd0476041436c892b01b205341f8807514a218d431b834912620654496840d119a04c401f8a57065a0c2c4f1835b081a120c3c184610de210cc44e84e9158e012a11dcac5124102fe6818c33029a036436c892b07e2041403a8931175606540c48b1d10f229443178b311672294c5bf820916f22e343dc8a5f0f6a002c30582c7188e314c30a89c314822dd45c489ab0c4225945198c3b189e18d431b8349192e127c0988cc1125a13946b08d35017e19642f2825d143a328c31f86410c062424368880108de28942f48c5b18ba23ec4b3829f052a1d845138769047234541de83b70fce21dc2098951124200fc52b8ab3061611da0b1ca4d037101d649380751242057c491407598662dfc58e88790412002c0ca814d125a24cc20689270a6218345b48b77171a2e8c309803f1a0a1b64495810501b20fc42728d611a6a311c0c4893114ae0cb45d589c313c6297c2908cc10f6a294c6298b730c2a08ec519835b090612641eb807512660534496840d0766265a03acd15092e1e8403a892b155e058a03ac65909da325c3cd8799085e1d6423084bd00c2132c14f883900ea272a11cc62f0c6a18dc52083490cb2325c276416383c22c74520881b127a2a6a0a6c6d91256041449a80d907e21dd43b9822510de248c11288051411041606c84c9124d036606c87ad029a04140b18771125612bc49681c9081a24cc11c893104961354398872b0d7d08e6315892082df23c42fd4163864224cc206892c820b21940a6892b01b2058c0b789330db2104c43b87710eda04120b7c14d081a24b20b1c14d064224cc206892c81b30654210886502c61b6449587ad029a104c051818f0e6a24b4206893302de24c40ca841f0536249c49186e1031e03640e3823910b2248214dc1bb0c56248426a80a90473120c49689dd1262092c26a831314c202ac48083410d7e11540dc81d702561aec47b898082df1dd452a41638db224ac43280a3029a24b420689331982104c43b87f30fce255c61987ad09ca0dd4241845508d2249c0ce8d611a6a06544918aaf0dc224dc0b7852d0a6a08943bd81ef0efa0a6c0b180f1047105be43286d9029a104c4958877125a103449987f30146067449189370dc22abc66087e718661eb42728375090611542348d611a6a06543788163924e14c45bf8b1d10f208245b48b77171a2e8c0c481e10a42294c5b9823b133e1ed4005860d0c26311c62986151712340c4998c970db22eac4cc85a7146626ac54d81d71876188462783e90bca1964520881b02de058c5618ac111ee250c07f870b033e15ea221c5ef0bae1e7a0a6c927029a24ac4908a7b1242248c3708998829b0654210814c875f15ac4cc4105844a1fcc25c89230dc204120a6c93110ae249c0ca86d912561eb4432852b075e248c2218d1503122c7455781e10a42294c370841f082a1e942ea86d9125621940ca87ad0a560ebc24189230dc2139449689310d1e105420f8189163a2abc0f0852114a6110c68a87a50bb20dd40ce87f3029a170a2ecc8771332176242bc24b14ad1e964668531126224b4272868f0a1a0d0412f8b7f163a21e41048b79171a1ee4005860b1866184c6b084831982311c69a81270ad615dc25c88770bb2075c0e981d50ffe14fc5d58b690fbe24fc4af8b730f4a340c51b876d0f362704269874e8f4b0d6c4fe45d9925a00fc1968a570492090c2ec83368d1f120c056872b0d1e075c48045d583ae169a0a6c931007e0cb418a88590b4e075c0a685d48d1f02a401f814d10721afc398414d82561aec0a644438dc2120c36c89310fce24b452b803f065a092c121859109ca21dc1dd8927088626642d381d70bb220e4398804d1519176609586bb1165116601f832d04c10ebe0ca87ad126614ac43286d91256248c20a841f06b624b401f8a431262139422c83ae89cb1dd43b982250bb11166196893306b61b844938a8f09ba1394196803f126611741ad80ad0ad6143418a834114b611640e9812b0ba9139627285a713321cc40eb83150bab2a4c54644e5807e04ac4f381d70b4d110e50986e10dd202b4286825f0f4a07042ea8443126e1664272452b90ca1eb449580a3064214ac495886501461eb419089271262295c1258923143227ec347452b8d1e249c49086cd0a560d9c48188570c6e16924fdc9230dc20d9c4818803100a18dc082432386460d044e3495192a2249a432c41903291eb649a892712561eb420c81948f5b203405187750ee6089449a86d912461b8450483d9100a2774437462d926a239c0b543e99a2a097450e8ca30c7e19043018909063e1b442378d1d144a194c1f485e88bb322ac43745b395362b0440d45a38032005c00d87bc8a4f31a431044f393a214c449344ef89e62192276cc3d09da313c31084ef145d13c649a835b09060ea21f9c9270bb20fca277c5b304b913261f8819b101a028a1f9c53113a10fa662d8c5d12ce13bc32142ad830223da126c70f1142253a0f6c24d0b4506561f986d90c5a065449884a71256249431786df07b2049c4918925099225bc0ce84f0832b24ac0ca892d124e24943178923019e1584490419587e6065436c89fb125506561f9862d124a24ac36f86d9163a2cbc49389311982) (ReplayFast.packedGroup 6 0x1b6a2b2c565126108e611c89348b9b1734493409d813a24c2480c0ad1201177606185dc8bf717ec4924443888624920cac1951255116622c8920847708ec4914323864624c22b0c561125501d6201807491f72a34490426b848e09aa47aca8f1269199e333892a91df100c49d48e58ede285a42ac373032e2152346c9350b0a273c2b9430783aa0c1a25ec9af0d19093e25e89228093093c0244125824a24aa376c6ed11dd1dc63b88a1885eb0bd4655425984b20df2243c969035503b606580ed126a239424348f392561b3409248d9807e19d2469c67302f122f602b86728057075c366802a828f122c24b4141828e05042ea48b786c20b5a458c7ef13d910b6440842c83e707cc10844fd840a0aca17ec05f037d0bd665682f505f9130e49184fd0aee130a443c8bf0b09183e4958225015a183a441c04702ed21ce1c480fd070a232402d88828d2b1a54555486991e6299c06d84ac84270ca403b82b283eb07d410945dd911e1772432c40311c10ebe1d7892a90b324ac3668124804f05ec013817290af25cc0ba484d85c60ada41ec03f125907c610f81f090771a0c26c47f78f3a1b7232acca50c7e180c326865503b217fc28287eb9a5a347436889090fb30b9465c47cb924624dc44347ad88d222fc4bc455f925615ac2af47a584461c7c169479f894e24c237fc1f3042508b632089091a2a34143688d1d1266194c1eb822c8db713d451946bb8c061a26326822c8cd301f42be460780fa181c2be4515880e0702259c6a90f8d110e0c0810902f50a8e1518932881722fc33488b487f701dc42443ed8302061433982190d750ea649586c70db6169a19ec179022e123c370868882d3056c0b481c0866b0ea449a4307867a102a182c92100f60cd406e80cc856b248419c805683df236415a413f85f224945988b3907d1025e5b98b8f0f71024e0eb85a48087248c49987ef07da1dcc3ba822512621b8453580430432136c2898413125a1e7c4968413027e1bfa021c9330fde27344bb83ed0f4a24cc49887ef139a25dc3b98775044a1b8453583ed09b6144c2098043060a0c2c1fd4043925a001449987730eea0894498876f05b20b44049809708e6145412583070b2200fc021892103de15ac22184b28a2b1dcc3ba82250dc2145447a89208f4b1b843f787730eea08943b784db0a26104c49687a50ee61dd411289310dc229ac182830b07f51e9602a879f8ce61bfa221c0c9088504fe09288f503ae04fa3cdc3450f33088402a413f924222cc496813f065a015a3bec23d12591bfe09288f503ae248401f814e87f7049447a81d70ef50fb63b98775044a24c41f6899107f61bfc182830f12461b8409288f503ae1dec0ca89268ef72484496803f00ae1c1a37fc9310ee61dd411286ff14de271c196892c8dff1dcc3ba8225124223d437089228d7728c424a44f593860be459c8a5316ea13d4550892686db0dbc1b687308d3b087c1b689f28d1f34b4300c5050c010e36370838c8cef061401c8a7e8b0313e456543658b0224d2017c70f00d200ba1b1c3f906ca0d8c1fb89310e620ca4215465986c22322295c52b1261185e16a861384be1d3a2fdc185008e123a2f7c71f0fa61d3a2ecc40d1259175e37c84948817102c3e545d5924e22fc2db45c99a2a22c21d4c485075115ee49a88bd0cd215ca2bcc6e10d8915961968731122114d62388626863b0d1418e452b8e6210aa287c7eb157513b656185c9158110b649986d70b121bfc216414d926a23040a644c98982050c11944bd8aca26d42b14499822a234a040c09501010f761f183dd127d020604083c288ef243449a446d8e6216aa217c1bf064e011c142431d8e620cb418e41398692286a09bc139026d0fc6365857e87d3062452940678906019a1d9c6db0afd0c864268d24858f32346818a25193e11bc65d8909058225c2119c83b107a08ca14dc5030acd09662908a530fb2281211dc6e104b108e624483a88023120c008422d992e2894320846f0606143a09bc137037106763f788ce832b1b2c092418f96d22dcc55f8926829b15e44eb8572824b16944da857e820b06740c788768097012c49340d9988e186c30b8c5b18ba259c62987610f6a1a7405fcb9f133d012e0ca8421020a012c49880bf01b224840af892281b324b40c78857081a1fdc49987f31412248a05fc0bf1242057c49140bf817e03644988bab0a622dfc58e8879041206540c489c30a42294c5bc8b8d1746297c61987b50016183416d8c4718a6185449584a70c5e29045ba8b8913562594519810500961cd431a8349192e211c6b0818f044a048c4968d351982092c42b84b7081a09a449988cd045a24b402580d9017e24c42538857081a24cc4668bab0a622dfc58e8879041206540c489c30a42294c5bc8b8d1746297c61987b50016183416d8c4718a61854495862f14822dd45c489ab0c4225945198c3b189e041439a86350692325c4238d61031e0894091812510ba21a469a8cc10dfe340c6238b7f16d219642e985e50d4e2874651863f0c82180c48486d1100211bc51285e912ce1da40a68166845b345468189330c4230ec627862f1482196437882390bca349469383e7116e189c3018872829b1adc36e40bf8db224ac025824b020a063c0ca8935139a1dd4498892d0832089449d8a5712421cd43668535045a))) (q (ReplayFast.packedGroup 6 0x24cc31dc92d007e18ec44cc19301fa19d231ec1d701fe18f446c422b845624923d4c923126e1ea2445c6250329215e64b8228906307f42018abc889f320c302844e81ab249c45080d487f7248439883fa823f047c3a747538dc21ba22f2c88b14910976524825d13c21792253c469009a249c17dc8bf08350bde17d82f7125d0ff612384a707f91cde39b88e0821b04341ea83c48d1f0d840df821905b1186612585aa8c2b1b6420c8a5088ef24d43b784768b67215c0b9456f847a24b22b0c6d10d1d155e3f784da8a1324b401f8403065a091c048444d924a2cbc2ab89ba85eb1e7417a856e82130424492428b8e86139a128c7431309063e49a8371089902de30a861913c2314a00ac927155e078458e837d031e29044958015106202dc1288a9b05161424597862f12461b942bf8a6b0cd2075c4988933125a00fc47d832d081a013433a883901fa064a128c9230dca0eba05bcaaf03c20df40c78a4112562c742b080b7094e24c205bcaaf03c20df40c7883114822c744988251016e248c49586e5075d02de54d881b104e24c4097892d103e0cb4201803f016e1c1a2b0cb2f0a120a2c54d862f0ac2248a2d8cb69012d0e2622d845f127d08ae44c822a8703270c28442538a921f4c2d840a5893e128c49f4015801a0054052425184a2094c05240c587020e241cd40b7963a031405b85b2814b1d4c35980a493772ce452949af924624dc56781ba935724c441c8963865a14aa452cbab14bd162e2c58932831f063c5d58a328b8b079446442f58dc61e7204ac1bf06c2086415d80950929009e01387e502f5064e130809105e9052e33a814b0326171213cc27904c519a649586670a8e2254317857514ed04de3bd812b025a0cfa06bc1e506c2074c07080d6805f098402b802e8267229433488488127024c49580ad12462494317851c812724ac056892701261b2c506409381521a7449383590e62051c09b8113080203e41cd8673125a03e40e4892b015a258c4f78133012621043e086371219267e49586e10b4d00462108010933312e433546a78a0e1a9a485cb8d17451a9e48586a6920f22544834997844a259a4c4c9a714910ee61b0898913250ede1db83b8851b0a341b044c98992248a03fc4131166145c031807f0371130649184c10dc1264649a84830b85260e10d86c292f312342448584821304240c084e292e303fc33a4037806e1d422c3c83d082625c4496403d807a06140a7420791a2081c2c384130ce925d64ba8924823f047c3ac41658dc215240b24975884205ca4b8c9e90dcd25a6121892c91d724d424285c2911b08f4496454d850e1532373c413107a070a2c5c5871376162a2f8c6350be1160e47586e7111a160a05cc0b91269259e25784e6898f0d142634437891a10da448c62f112221ba483c90712490d46230835092cb11a4230868c92b3037c03d80cc92af24b419c803f0969220e49281851105096640d8b690ba6270c12c818f124e27c434d4951840a080c2c345c9921211bc18485c8929f0a54496484d88c21c32090c07b109900de0a184c102420702011c12d004600da09dc175027605ca411c8230d1124f6102820312661b5c3f485ac927724840eb803f0b25242e4f08a48920702342e748cf925618940ca4897989e1196524846518b914a65b485290faf270c520468f9a3a1944347454d83fa099a01bc92d006e240c2a6814e860f1284183423b92461f4c11d435189060d4203cc0e700f2282c12744e3924a05ec4ac817c87e324ac31286e107e1027e020809909c6027a2f9c92b143e049217ac0570aa20572052c92716d217ca04fc0a5013d02e63f787d6815f124400182f480e301c405780b9127d21ae10c82df05a5214e19484289043103c46747eb891a23a42e1457b926a1dcc2bd47d7917e1a320abc18101fa055a35ec469087a1612335c9330bc222040d34643926a11841ad83348aa7322c652863f0c0619343f5864289cf1fe4447886e8187032c06184678ff2223c41043b9877205ca232ca490d4e1d8462d444f85ca32d221ac9350fde139a1fac73307e9106e49a844f08a5030633181a6817702ec06082b287f31b3436a4363891626f2108c89704210c5e2b5832312410a9e28185010f190a964968247044d08463eb843482a70a9c312862f124a18cc20082bf12620c5c49883290f820a9c312840110d618cc317892508d21184232898308ce24d44a5868d091a054c24689310c4a1004319862f124a129420d83470626271c152825107f202b413a87310d46044435e87bd11ce021a0a9c363130624c419487c1080202a40558553042224c419481810d52060c21480bd126220d403b84671306119419487c10f7a054c0c3892f090e0c8c1a08083159908461cd80f901fa19ac3988211037d0d8e191892f073603fc07e8429037e01f403b894f02a50c5e194870c857f03f40c0839a854f24c431284010c6618bc49281850b460e6c1b180f9054e24c44c1872c854f24ec07c893110a601dc15380bd0cd60c5c01982bf121524ee1948835057601dc05e81fb0cd600cc0dc485390a624b20a9c40102a6053c1bb80f9006a19ac511490d926a211c5074903806e01a2079c10101e62ad4491423f847e2d0c1048879163a25d45a245818dc21a9227ac581124d0c7611e831c85930b2427a46db8592) (q (ReplayFast.packedGroup 6 0x1976011865c8a5f14bc22743c78786266c1e3454d8a9a24b249cc6e112710bee23482fa92f710644bd49b99a4a213c69343fd88060ff24dacc9714491e662418798935b26b449647c5925a091c4ab46218a4e1f14310499d887a0c4a4b3c96712611136597844c932f345432a489b8cb6226c3e2c9e1189d13962e987c4850f24b414384e484cb24b414381ff04c925262798a148ae315c436685a4925312bc49442f985f2294c5028949070125c6495862f0a391ff60eb889f08262a0a2d9c5b312491c6e49389a90a61114e41c87ab04861cc443e4399913e2ae21cbc92502e6123c0ef837b85ee19ca14fc1d712e106be41c87ab04861cc443e41ad835a06bc0be418d88d222fc2294085925620e40e380850ff61ff411289ff12450216042840d007e0cb41bd8591047a091c44788390f56090c3988089038e092c0c6840d047a091c447824b04be0c2c4ec84670dea21bc494871b124a18cc3ac82bf099506364dc822310de24a437a8633124a0afc0c68922810b103401f832d06f616440428839047a223c3d582430e62022412589230e3e10344e084cb053e03f4256839886f7103441c898d048e1eac121873103fe0dec0e387fb044a1ff449189fe86f702240e3824b04730814447886f12521bd41128633124a1c6c33985af0736008c1c8837b0471021601f840d1072263411e8247111e1eac12187310112071c125832d0fce21dc440886f0dea089431989250e360afc242835106160fd4491808f1382021426581bf0b220e5c338498d8406118410949698312294a10ac3450036085445b4967868a08f454e495b831228e2236c46d12610bb60c28181098d0b9e33982e705da24ba49dcc8b123f340c641865b142a18c42278603194a1f64237890914b1242e50a82c6920f1b4440048d983ee24b2458cb89017d228e4518854809f013c522407980f2294c50289491549113638e8b39140a113458e8aa48f73002c35f860b0aa21ee2099c133124d1816302892a81af035c490489b98d6281a445cc6b1439188663586208bd331a450e4241848217a205bc89b016d206e44d8c548f6b1ed405b423f847e2de2104c20916ed1afe1048b788017082400545d39036174a290c81b16e90be64e1852083c3270c17c407983c21482037c06f00f113d600986be87f7004c1fd42c9859213d2205c7fb0815221e366893a8af7221c49a40eb81d615ea18bc0ad062d1f5e458893486cb0d9449a40f5825603d22eec88b125511f623e89228a1f03242ee435d8eda143a0f9c1c7090104fe5d58b31047e2dfc0f989c3133a04fc1ae463b84162cc411f863b138629021eacb31047e082c1ea8bab133a297c3eb863a86fb24ac1be888b12450df658e887904122eac4e1837d07aa2de44ce8a5f16d2025a455c719135d1ee652f899c86bb0d7452f476f920e249238ec1e105f118ee5bc8b750a3d187e3f785128b7f045448f455196fe14c448544e583fe145a1eac00b16f2182a0abc40d02ad0d963fc836486bb2de45c687b8866324ac106c6e1075d07ce5bf800b0c1a182c2988b6b16ed034e1ae87308047008c4914081921e02042c8402380461dd44958773044a2822011c92b0ee61dd4112802307b21b82011c92b0ee61dd411289b503e624ac498856b1242008c196892c80471dbc38e848311b2111c011849712561dcc3ba822511561e7c26d84131262127c25184490ad6248448e89b5015a072430f833112420f5443480d304c200e401a81bf011608340284331907a19d407f87bf022e0ffc36c84e5049618ea0f9c925120e17da011c92b0ee61dd411288ab11b21e7c26d84131262111c2b58921123a02b40e4861f107a24b433a832d08b2015c198806b03e6256c124812d004616fa198c8ab125615ac49087730eea089446c879f09b6104c4988331126624b431e87bf022e247405688fb107a111c38e83ff0db221d415741f3925a090c0f9855104c5256e490892d065a0cda46cc92b0ee61dd4112856b124224740e4893111b220f44b4892d0492263419b491d83ae049226bc24909ad23660568931062a0cb449646bf8cfa1afa38ec92b0ee61dd4112803107b21b8207ac11101e9187e3ba8773124624ac30f81250d96249a279c4f909e51ba66238c4f0bc9166e56185cb1581135e1948243093700fc19b442b8996278a205c7330e390d4e498823d0bc506de223842a806302b4491856b124200c4496815b92b624c2018c49b124615d42bb83530ad624844da80ad1376223c018863511f2136c12584b708260cc40eb88d90a2620f409b40319376223c491849b126215d42bb89b50ad6239c056899712ce12bc38d86b90c4a270431981b712ce18cc25789850826223c4cb871b138208444988921125a0cb401f8031124209243d5815a806316ac131831504be2474224803102b506de205898504222484496832d124224b401f81b70826249c374872709ae1fdc43f8933057e080c27485908817166c2cc874e82b7249c0db800106a621f40dc8681126622fc205887f02da056c07f885482b7249c203815b09b2135c3ce49bb924615ac49080ad0f3e207c496449b924615d42bb83530ad624844da80ad124a14044dd8925093622424ddc79f103e24b2314c0f90735080616f82008c0b18a42c686630afd14be302852e8d77328c31c86ba91b3) (ReplayFast.packedGroup 6 0x3ee49080cf188e14c40f0850116622ce44b48189070228ec5c48b691472182461d8c4f192e33042938a491116328c31f864112120c245d58a9b0702248449880cf188e325c1fe8d350312345466083ad01520d3c5b48a3913a228544da846f05d6347432982a909de2b0c2c786a309ad00ae466849d0bf21bc43ff807d005503d601184b9119a0724095811106e603d40dd84af0dee1c2437d88fd01fe03ec43185cd0446104c0eb8495007a27da1d6c931107226ac1a780010c1d0d460e38a870046063c47a837313550bee6b08a15191a327c65a846f05d620041ad89da85871cf43a08a5084f314dc4614255947614841508b1d114e2cc211ac84309dd074633e872b10f9017602e84fb124504f649c8922814332943ec830308de18fc483405f840a171202ec92d0142140c02f89230a02223c24489311242248c3f3803f06720ff412c87e1022a074422f845b0062233c11a824b08a601d44f6829110aa01740eb813d115908d619c893104b21f8422d845f022a122418d8235110a0d041a380a90f1226041db8179082a1b4a0d0c07504f1017e49180a10fce2484496803f06721d4c37086d7122e223c17d835103a200c42ee88e70b021a8c5428207000a1c5410281a100be2704339824b11ee1b9c21941d19262248419c841b0776063c4c8845f08b60dcc1d68a610e5626ac12584d70b5208bc03b807503a60d041a382c3127e260415c825503a110ce07f8828818324b401f83390406255c4c589e28143248c27d892306a228dc28080c11a06193c4988921125a0ce412c87e108b6117c2ee8483022a0ff401f8a1f05f6140428186e10142104c219885b10ba04c41488a2100ba075c48085a906820d1c4c0893f082a123a219c921007e24c419c8a6f123a04642d4887d065e090c1a083470f12260421940a1822a24c428184db0262028405689dd0b52108c1a083471435028622d845f1262248428186a309a2092c18d8341068e26040a7848f02b20284369464f925a24c45b483fd1a6a06240f08b3116722abc4b486bf05ca325c6608c471a2a320c1be8c3316fe154429885dd163a0e0451d8b89017e036423886270c0628e43048c3b1126328c65c89090da234743298bab0b850176490814f030e19cc03d8305011a0334369805d0379170e5988381147216ce1728c97190630cc4968a9b112e274442b846f15020c042f58a15153e0dc662d8c5d104e03cc47140c18182274c49882fb09fe24b449083711042072431a8a6f123a135c08c4371924224b449883390906170c1b883730e5626ac2d482cd045d0306490892d018224c419c825911d6121450f83fd05f613fc26d86351041134608a84851242140c43b84230b66021c0bc827503be19cc351830513010966498837106e614aa060c2fb09fe030458e86cb0bc213644cf87690aea2662060cc831536078451b850116622ce40c48a530d7e1544490892d06fa30cc5bf838114762e2406c8471188e14c405f89bf12620ff469a82fb198213fc19c80c1015a15d42c784d109722b0c5578b6910ee21c44e582590a161d0435c8c3b0a0e097462e87ff1916124448f88211ac1030649685490dc224c417d85030d8a1fac3af81650d1607044c887ef0182193a1fec41906d70dac1fe4a37925a245a519c381147528be079895e944717c40ff4a1f86ea1fbc2e143678fde0d9a50ecbab13a1241e1608906943726040bc49f387ea1a8245ac18513ed0ff609783fc8d8b248401f86e10e560dcc2c086a30676298c33e464f91d222fc3f786c513e622d22d9c5030db2193c2d9452b88a614aa353c37308a6298222bc9d10d4d0ede1db81591302115a50cca190ad6248a50cc2390d9a169a50bc9350ff2273c061890c941b17ec45b464b8a06045c3258178941711fc38d418d92660704542818d080d281e5248856940b2ce44b4472791e21c9a4fec13107b127ee31a857e93e327644e8442d92661f9c216474d8e821d344f844fd8a6202fa0c6c48d0319043e08785b286f70c941bd42a58b1611a427e4227854a07ac11349d793ae322a34fc92d064a080c02d82bb044e1a7c13449f3823618d420749f198ba27c202dc20308c2016a494c33900ee0a7a449cc3b11351db644789288d4313fc09c440b8eda102a1bdc20308c20aec02d837a8b7f04c4092423992461b820ffc8bf112507ce1fa81388113122c2df40858d0224b40428a570d8202240f986a0811307e40ff86810e621b0435086b3038e022425782388abb20442ae49f1988e29ca4f6c131025e139a4f4c0f9057619c41b04811804620424f0c48306b6115244dc81b113519663268658829b1dd40a649d996d228e22a9cc830aa5275e55b8aa2939f223c47c436986d20a8a4e6c9350fd215ea15dc20308c20aea14fc20308c20aca0f5c24b111e21ba0f4c927119a07ac0f4829f0b6d2196432892c87d70dd41f5841309b52376206892c8c3b1b9430e8b1d05f1131626280231169196646e86008ac334542f48ca305ca18c465c8603121215821e6cbab124a06241058a3b0a521c6a1c4c401057d0a4e1ad84968523008400d8877125a104c41e81fd067228842c882910526026404183cd083e0e2432c49cb8c6a21c22ddc5bb01ca2482032c185008e01924e3c7c102a624743de49c38dc22a124ddcca30c7e180a4cdc25f0ea1))))) (q (q (q (ReplayFast.packedGroup 6 0xfa435f855109fe13ec0c4893116fe14c40098935117e357c69a861f0fae18b405c8b1d192e0e0451d8b8905522abc1728c831536078459c83e90d7e15440058b7f0a6218340c48b1d070228ec5c480bf05b6325c623892118660364238862705ee30ec4498c4f194632e42e488571492097462d8c5d0ec2253c5238b690a150bde5d58ab685530784005860d017e0b6c69a8cc112421dcc3ba8847044a2a4453782c3093a24b46198c5d065a0364154831485430d643e08a96846f24d447389cc83d327c461e406185ee1f1a00ac92f130219cc03d82ff056d004e49689211262004c11e87f4802724b40098015124208dc0cb8931035e1cc405581f709e9005649681e91262330464180150a622dfc623818900262a6c0f0850306fa2eac49184fb09fe1404370875316620ff45578b39054234d45b48a53147611fc51c8c33041216c418e8ab701b2274461d889308e2141c2f28c8b194a1f6431f89090612018451187271ac2257c50a844f08de0bac40b880080c30ff469a885708de0bac1a683fd0dc2248401f83290896110401888e70c3e04842c084930d462a1435a805d000a018451e434d9ac2205c400431f807e0afc101842a83d324b46608931002a20446b085f10a622dfc623818915360784490837d007e0cb4491850113e62cc464b8bab155e0ff42418b39054234d45b48a53147611fc51c8c33041216c418e8ab701b2274461d89bf112e141c310888b194618fc3208909061207a4395890108aa075c3658b1d01f6289423782eb100210341ca867483d3269444786e111da00fc3f384d500ea21dc43f80d103d21b7403e8599110e169a18ec6bf0b62229207aca27104a061432580f485f734946938321104a213c2de42a1954a0a8458e8ac30d96163c4cf423792621eac1a741a98bca30cc28340fb96622a6c1c08a9f1472209c0798786802b24b4498801307fa248c27f801501f5063e498832d031d046e54d89211492119462d8c5d1472253c3b08a47054103ee370892112620cb401f8a6f123a0f6418a804f0aea090c41c84b90f12018445984da802b24b44988635124603ec4f98b6907fa34d40098625002a0784323820b0d7e062458e8b31070228ec28f800b0c16229416d80b7190611c449083290262046c2818531031a08dc61e881b113634546198d6112622eac1948cc105ca033c40b8c47035228e40c78b7e846f24845d58a9b16620e0449889d114722dfc0cc8197034a1eac12c89ab0ab21bfc55787a109e5063e0cc81970f5609640c741a99a06320c4e888971916154c48f8d251a4e1f0c525418f910a26aa07dcc971246004c312801503c2191c10586bf03122c7459883811476147c005860b114a0b6c05b81311a2a140c3708237125a30cc28180130c8e04c449186e103522dfc312820b1536078435f8189163a2cc41c08a3b0a3e229400a89311242033c623873b155e2eac1fe8d35192e002c30582db016e330468a8c3b0c42313c07d8d6105ca205c31382fb1946063c44542fb9a06180c64b8a9b124232e448486d10a9e349469387c307ce210c4ae8a4907e6242a11bcc8305ca11c4313892112622abc1728c830a62325c5988381198206244968c3307fa033c0d48c3b112634d45b48bab188e2dfc6518c4f147232e4232890910ae0c2423782eb1a3a194c2d941a9924224c4196803f090606a40cc8197034a1eac12c89ab02fa0d3c37f821f0ce602b402980510d4603320c7c5e514920dc41f940fb80261894323820b03c21afc0c48b1d16620e0451d851f114a00544988921019e311c39d8aaf07fa00fc46689230dc2120c27d800b0c160b6c05b81310c6a112c01187ef150e12bc11287090df618443b482230e921cfc24a887718ba104c0f485330382204c2ef87ff01f616b40eb89e6831b22fc207819c81eb1a5c29e409582420252045c9591241017649084d70d8222140dc40138026248c490892d00ba24c437085f11022223c27f84fb007e1f9c466848306a2063c47a802b136e12bc0dd83730e561d4c03a870913561b5c216818d0116081c2d680050ce6075c2df88a0805724c435388f4802724b402e892309fe004c3b889f306ce12e40e485db15221efc08b84fb069a13fc25c83f5134a2484498832d119a120c4db818f063a1cc44d584d50b520b34165859700fa16dc34b876909a61c2c389875909761b6442883c28027248c27f84fb125a24c41fe8921065a017424183510056096447a861f01ea0eb4009852a8057248c27f8921125a01741a884b91262033c6238483192e14c40f08aaf0a022cc459c89690d7e13ec01f832d198223341be8c3316fe154401581e1124224b402e8923155e14045988b3912d21afc2a88b7f09fe0d4449880cf188e120c37084fb07fa00fc0c4837d1866187c58e838114762e2427e80d9137e03d41d680130152022c4b1825701f500ae4db818f11ea0dcc530872b135600ac5b4808b16e62e2405f80d9137e095c29382370d96178433585cc846f120c4db8d030c4e180c54d81e116622ce44b48b731712062458e83811472182461d8c4f1ac20ff469a8d15149208dc2f48825194603cc320850b12120bea154c23d188e26fc5b485271472189c3048c3b189e29242f48ca319722424184831f08de32d464f8c8d143a285212bcc5b134e095c299869703d1) (q (ReplayFast.packedGroup 6 0x108428d42a99abe172430082291a5a1d3451382a910ed0c0e00082e5192e320c17c8b31070206240f086bf1476147c5bf8b8909fa002c30582db05ee02dc23886271866224c6518cb9058230ec490803f0a620ca468a85d10df62eac5b48aaf1472115c11483030da23474329842d188e01240088336885b2cc41c08b7f14722eac2988cc10b6510ae69a8d5f0c023304463441b83120be4598838114760bdc6198c3b0a622dfc68a8bab16d22abc2e14361924200fc2b98523087a112415b80cd020e11f42dd836087d315d4336859f0d450aa6209803c814700d449982310c6e18d43f7890d088e211c45f813112ee24844918a87044a24b405184fb095e075c37d8a68814724cc38487ef007e081c051803d082619da051c4fb095e27dc51a8610806b24c4490892301460fa401a81e1163a0be435f818912460fa4044850116620e0451d851f188e028c1728c831262140c64b8bab07aa0f3452f80b708e20d343138ca3197224b4098892106521f0469a8c97081a0d9c15f8461135a357c66085c9045229246278c33187500d648e8035025a04ac207892c806b0ca43e0803506ea051c15487bc881f248419484dd09350fa649880a312460fa40f08b1d05f21afc2a8800b0c1618bc598838103122dfc51d8b8909fa0b6c0988921014624c419487c105ca320c69a8c97125a30cc060840d05ee1ed461d8893188e0c7c2388c4f194631743138a490c8208a408984611abe33042e443e9923a29bc1f483bb12590fa6490891d006a20144018a088777248426e803f06761e2201ac3290f82168c25684db08260afc3de870d10a6086421b80770bae125401a83770ce90ede2308d5f0a620ca43e08c831a6a325c21b8cc1076e075c4808bab02b6274461e86e9113608a465187d90b910ede20682bf0f7a27941bb849686cf248420682bf0406137419482b304021c3410983ad0ce202f407c8a94822724b420682bf0406255c194870d04261daa086c21907a60f0a062c921125a0cb401f81af1131028e05188c1126224844918a6f018a1dcc08685bf0b02282439184c509b6104c1b3892c821b028c4988a6f12462474460892d12420cb401f83ad13ca1e8c00280ff09f62aa2062c0a3126229bc49186e1123a2a1c08685bf0b0216642ce85770e46230c26d80c5125904364918931154e23043dd8497014624741d6892c818b104c4608921065a00fc22c83670c7a1e8c0dd84af0b6e21bc34a87490e09028e46089311242248c31a81310c6e211c55387bb076e15d449b891303b6031408980a304461e14496803f081a06bc50840c59536078458e82f90d7e06243178b31070228ec28f83b71756297c1ea89230b1e2b0c55786db016e1ae4056813107ae34545bf83f3187a206c3108234814704543ae84970706043424a841f014603140c281830ce621144c74235963a2cc454d81890db6078417c86bf070228ec28f8a5f16fe0fcc61e881b0a62330446089211a6a325c4968c3302b610342838c470dd22da415f888b01f6328c51286390c8211bc18182eb06123474328826d15021ffc11a43b7918218dc31a88470f762a9c24b81311262248449186e10d4624b41d6c4dd06e32484196803f081a27bc398802e86db24842d182bf06c200fc19c89e50f9200bc386887312ee08641bb849486cf075c31e832d007e16343d184ce857724cc192820305760f3c16e8a5a869f19c425641038e5e1072078c2291341007e010801f135903be07780f112bd0406080810312bd005e00b801913590aa646e82be84db2c7469a8b7f0a62157454f822c846308c4097825d8462248400980b9126209b45d5813103122c7464b8935117e1fbc2c2834f1abe2a6c4968c3306fa248c55780cf188e13ec27f850105862cc431d8c5d14be186c4df852706a22b0c36d8c3b189e29244458ca30c7e18b46238a9b0db630ec6278a49192e297c4df888b1946190417c8381147633043f78d350b92215c12e868516fe14c45c482a886a3163c2ca89fc869f004c3eb426d8c3e24d2118c921126208c43be87f48463004c49a8231117e18b212ec7730eea211c112890484632484498823105fe24b2118c92d186607844908931124614045988b3907d21afc0c48013126a187c58e83811476147c12e8bab14be357c6238cc101720d3c681837d1a6a0b946418c971a2a13ec3da84710c4e09b454d81e1124614045988b3907d2062400989350c3e2c741c08a3b1a6a2abc1728c830172325c66086bf09f6311c6af800b0a620d440e68019144e2eac1188a2f0db50d460098d5f1242248c66089350172320c1728aaf1a6a187c58e8c9706fa1ed423886270c06311c4df85011662062454d83511906062454d865b135a209c5d586da86a3328c65c89090da2153c3e1895d17561b6a136c6031906325c68a8c3b1126313c6518cb90b92242442b86d11492153c62d826d18b90d3e1be81891476187c69a82e50652320c64b840d057e1f045b489ad08fe186c27e84710c4e320c64b8c33137e196c65183cd197230ec2e48c4f140d09760098935069e097449187730eea089445f87ef0b0a13fc42385db0b1a1a121a7c0130fad0d366198892863b072c49e425d84ba2484067892c862b022c339425d84ba24c4490892d05ff100c123881f06da201a12eccc103c2248c2808b311672) (ReplayFast.packedGroup 6 0x223c257865d00ea0214499403d924200fc49880090ff2140c05181eb0d8200f4095812302e500f609d800912621fe405181eb124624841968503007a24cc45f803f0ff213ec44784db11de1b9c459870701fe0c720b9c03f111e139c4778a42827724c400480a3027604ac3fc89210a0607ac360803f111e139c4778a430245055e490803f065a07e407e8731032505161a28921007e055c3de83710436015209dc009118224c43fc80a303d6248c490803f065a13ec44784e711de290c33a870701fe072c49e403d924200fc19689e70b46055c4f2803d09ae1c343608377129a0cda082c14f030e248451087070ef60234174830f05a902ce10c88b6814724c4004892300d2122c08a862f0262248419687f90a06239c2ae809f126608c411b86bd093e04841cb83bd082a12cc182409f92960d9a034c8e70dc21d4c49089a509f608444478a85000a01a40eb891d0d46240431a85990aea00c44b386dd095e18b445d80d080d3223c2ae88e7124200fc3fc8069025a04c409581eb14de23bc19f40698ff2248401f832d075a24cc45f82310dae1af4090867311ee053c07f89ea807b1b243874009924600243128194806b211c33640099a2a24c449089230a0634d458e80351266340c45f87ef046225dc004892d01460b9464b8c8303c22c7417c86bf031218bc59883811476147c49080b31756297c1ea83cd016e11c43138b6912a607540e981d712620ca4098803512661fbc45f89770462340c68a89230a0613ec01e80d9198201a4301809f083e10541da81e503560b4c4c7830b035a19cc0a28090813f0b9464b8c3302e501a666082e50c5e04c468a8c97069a328c65c82c112121b4468e86530856349469384cd07c60d8420f8104807b078417c86bf16620e0451d851f1756297c64189211a6a325c5bf8531120228e4660815b13a22abc3018c47187a226c65187d912121b4468e86530b85002648e84db082620f443d887f0cea24b46198501058618ec62e8009007a04b4095835117562b0c52f80690c2a290c0914069924224b41be8c330f6a0454598832d0312345454d8c97027609d40ef8a6d155e33040ad84590db6311c61d873b16d2188462784f31492222c50a8ca3144a18e432085c90c06357c344849f088e06bc28c8d2704c60f9c1f1809e807b2484496832d007a1854125877b14dd00f60a7892d007a01a408a8921065a19d409d827514da015c3bd81bf0fca090c124830b0432018c4de400995362c7417c818912461404598838114760b0c62e863b09f626941be8931123a19d407f88bf1a6a325c5bf85310dc229bc0048b8911f613f403e87b516d216dc51c86970f3a1824412859b1876206c3108bab13a2330455781a9048217a435d412392420cb40fb8336820b0ec424340d9822a07540e981d7065210f42518121072e10540f282b709d601f403b80bd11462a52059c92d055224c4051803512661fbc45f89770462248c28180d9088e1f5c2bd8921007e0ca4317813112661b8434386830316106c36c83b5020a15d40918921007e0ca4370818b038e10541da847d01662484194803f0116060433988b7000a0c3c37883148167053c0598304820b08940b68105040e104c407806912aa0ee220dc48f12fa071c43580ad117905ce3178131091e061451383cd02e50c564a18458860b05640d681dd1329071e247897d08fa21ac18a418b830a00f40ac848f035a102405981dd076a26520b9c64d112605063cb842a816324cc3f78185007a056447b841304ea03fc2c481a70b6e05044bf4095822a2484247878d02e60ffc0438185012a077c053867301620c1449740d98c6a00d449987ef117e071c660857b0fae357c61982a90ab6248c281893109f62694490803f06fa028c641862f026208c46818d350dc2002446d86830316156c62381e1163a0be435f818916620e0451d851f0262325c0918b690b7216dc23f86c70d9e03fc27e80d9079a25b447b89bf08e230ec0c28c4f144e0c0a0c5c225095e062c0b6820706c21b6421189c1033e104c43f880f0b6e05a419786c706221cda1b0c115091e22d41ff4303949215820e3c2a91246140c49884fb134a248401f811501460ca431781310c6a00d449987ef117e25dc118843d093e04841cb841b095e1b84224843d12420ca449987ef12ee071c2ba854300ba0d8408385a10246025407f86f1007a050418181c088371b64211829108261c0a1cbc48f072e1f1a181c413034d0aa649680a305ca325c6418b1d05f218bc59883810312078435f8a3b0a3e2dfc5c484fd0016182c16d82f7016e11c4313892309f61b840988035126608c46818d151a6a30cc4498ca319720b0415484471abe330448486d11a3a194c3008d2d1a4a0e9c07a42a981460b9464b8c83163a0be43178b31070206240f086bf1476147c5bf8b8909fa002c30582db12620bdc05b84710c4e00d46818c331126328c65c82c11876248c370850309f6248401f81310c6a24cc11887ef117e345469a82a905ca325c64182f916620e040c481e10d7e28ec28f8b7f171213f4005860b05b60bdc05b84710c4e30cc4498ca319720b0445f89771a2a071c02e8111041e311c66089090da23474329841a85530894257830302da330410389090da2347432982a912420ca421e88a9083604843af8c47118a))) (q (ReplayFast.packedGroup 6 0x19cc2c081d71306062c0aa8337040a03dc14688c88277104c09b41279242030402841038fee06c42b440d980a2088400480d9126622fc3f7897712620d14168847312461b840938435027602b448083a90ace1b3c3a187cf020504ee4b3892c824f2484008892d043a159206cc05112420302042c80510062a2a028c05101b2021449140d981b2057c49140d981b22eac0c48b1d00a215743fc8d351abe08dc1b289331a0a33040d4812702762cc436f88370bfa224430284ae8353014449082371266157449883290f8218b423482010bb2248c37085810d462b4209dc87905f21afc2a88a5f0f720b946418c470a622dfc64b838114762adc05b834d08e2328c3138cb90c06242436887931a1211bc11489230dc21d4c3f1895f149207a462740d9963a21e417c86bf0aa22eac52f87b9031201442ae82e51906239c623853116fe34d464b80310cce2cc41c08a3b156e02dc1a684711946189c65c80d91266340c25482c1125a30cc61d8cc112122da43688a390ca2274444b822908de342468f8d2d0a0a109c0ec89d509c234a432f83010bd603ec50a8ab1020203bc4e140d98062157449088e70ff217644a5835b040203641d0893106521b2442689230072267c2c0889e81b308042ec88bf125a255c101803f0672092c15986c913da01f412640cd92660f5c6828d350199014602889230dc20eba066c0b7069a11c433d40519246014431281948137248401f83390e0e092c26b85910c2a0444487405192461b8449080091262014440287ef10061c8c4ff85810d4618dc49689211266137401f89e70e6226bc26b825f0631014604d8aaf1982311c5d58b1d05f2062449189330cd22cc41c08a3b156e30cc61d805105ca325c64181e10d7e154452f87b9016e11c43138d03069a328c65c82c11a2a14c45bf8d3512121b4468e865316d2170a04dc92d1242014449189310652078458e82f90d7e15445d58a5f0f7206241728c830a622dfc69a8c97081a1374101803f16d2290c5b986f5156e2cc405b834d070211c46518a390c4e32e44e88c3d0dd208a404d81d70b7e330415f83b70b921c341b382131abe01144f481b88137248401f84dd081a19d407c873107760db2028c92300a218940ca40538eea2a1a028c0091246014402989330b7e075c095812d126224b420740538b021c8c09884db082623042628931015a16fc36381d70dc2248441e8537125a1f3c19689450c7a1e8c2e585d50cfe158a028c923027624cc46087ef12ee24c43708921001224b4196803f01b218d431b809b108e2a1c0c3822300a2014c06681a91091026e6238bab15362c7417c8189124604ec499866916620e0451d8ab7186630ec62781e10d7e154452f87b9016e1cec3108aaf0fde340c49888c1124234545bf8d35192e18d431b8847121a2a1c1128187095e1bec38482231982026c1a383410356006c00f82ef14ba2924313888b0c06328c3448a1507e6166c2768ab504f21d5a0d5cc47163a0be40c4838114762adc6198c3b189e078435f855114be1ee405b873b0c4224b401f8d150a622dfc69a8c970ce6291c1f986e91116328c31c86030316074c0ea8b690fbe208a04dc921125a00fc46087ef12ee24c404d89010e560fb43fe409b924624c446087ef12ee0b646608c4715362c7417c8189070228ec55b8c331876313c0f086bf0aa2297c3dc80b70e761884490892d007e0cb468a853116fe34d464b850d0b56111c1f684950ffa026c52383f30dd2222c65186390c062da412b853f0bce280c34441a9815a1a8a06cc921007e24c419688c10fde13143708125123a29b406c8557128a1e8c20985370c7a1f3c2e585d50cfe093a0c5c9f514fd061e31a8a0082772eac660813b155e341454d81e1163a0be435f855114be1ee449189311242311c2988b7f1a6a325c4968c33007e137420687b5137e2da415f8b73156e30ec3108c4f030e005c080801f0faa291c1b886270ba6247430188970c5e222c651826c830f34141eb8b1d1536248464b8a49111615846518d5f0c72120c3018293045a2714272413b92462eac3f78669155e311c0f08b1d05f21afc2a88a5f03122cc41c08a3b156e1cec3dc80b7118225dc66083d7124624c44908d150a622dfc69a8c97125a30cc01f84dd081a30ec5b48621189e046c07d888b144a328c31c86410b92357c1498371138a075c480823481e330f462785e481b31b1c1d940099246002411c86cd0ad6169a004c923001218940ca40c78c4a1b2c324815b125902163fc86ef03c615d43b6406992a607540e983450bf6109420b81e5106a0b5c063827100c900f610a81be801324b400480f1126608dc490803d12462474317808501e2002449982311262075c2df80690a060362078c921126203c401f832d096903c60048923124200f45d581e1163a0be435f8b69012e297c1be891d0c5e2dcc294871b016e02146418471192e0b94313893103ae16fc034823d1982311c1a68ca31972242418480f1186630ea078cc4f02763304447824b00ea0cb469a8c970f820afc078888f00ea0afc4c2832d117e2054089857d072a01f4338842881e3028c4d68d051abe03c209dc933046e00c44cf40f194921b44078879281471a040d740859246248401e891d0c6e18d40eb85bf1262002403487f90a06211c48683e9044a) (q (ReplayFast.packedGroup 6 0x24c41928051008a086416f8091061a0b5a022c921005e04c401f8673113e2402017c02312661fbc6818b1d10f218bc10586bf03122cc454d83811476147c490803f06fa04c431b863512620c9449180510916045462380091a6a2da423f84fd005e011420984090822016449987ef124218d4211824b095e0c640d5825f0fae206437040598c8a01ec413869b011a27244c780590b9e2abc06d80dd07560d1c53a82c90fbe24fc5d589d1016e1cec1df8c3d0dd210fc6608621189e222c6af890d0f5e265a03dc05112620114208848b022a02040c28181030619cc3478219068e01ea040c051022a01143178131082200bc1058b31163a2a6c1c0818910f21afc51d851f16d211fc27e802312661fbc681892106fa18dc31a893105ca34546238d35192e05ec5d583cd03ba077c55780b7198206ac6af890d190611c41a686271946180c65c89090b921b441148d1d01e2194c279842b14e21f7a03dc34104de0f0a022c02f0c5e082c5988b1d15360e040c488790d7e28ec28f8b6908fe13f40118d03124200fc1be813112620c941728d15188e014464b8a21008a209c34d808d05c6272402b85cf155e03740ea8347059229d43ef8bab016e1cec4e88c3d0dd21884627888b0c4e328c65c82c10c9a06ac2154045805e18bc1058b31163a2a6c1c0818910f21afc51d851f16d211fc27e802312661fbc681892106fa18dc31a893105ca014468a8c47192e01141d38c331a4a1ed44df8aaf198206ac4868c8308e2189c301864d085632e465188930cb600dc1644045924200fc098802f004624cc3f788bf12620c94028848b022a06ac2bd8081124200fc339889f114220ea01bc0f3134d00be01189330fde248431a8009005e104c022842304961ccc18c825f006e272406f87ca806f00bc022841f00a224c44908413004624cc3f7842304960c641a0825f0c6a248c39989370db222fc01f8131064a122c08a8009006e248449987ef117e00fc10281fd0ce6062c0eb8492806f099c01b821901320f1201bc4110812248409881150ce600dc0eb81d3029222b449f802900f606fa01bc933124200fc19789b311ee06fc07f88af039a251c0d382230d6e00da03dc3e1038a04a2022c02f08221024209802312661fbc45f8921026218bc498832500a2122c08a83c90c8a011404689c900f6173c06d80dd068e24fc1ee80a712a20af2022c051022a00bc204862f02621044322848b010e0f24209820b16622c741c0818910f21afc51d851f16d211fc27e802312661fbc45f8921007e0df431b86351262248c6238d35004e19cc13a81dd03be123c1e680b70e7600ec660804500da01ac1f383e10d46162c49f893702da1f5c04e8855035d01165d58aaf16d22a6c4908b31064a06241728c97135a1e840df852709e600940228627187a1ba442484b108b217a403b86d50292328c0b189371972215407581b680770c9412d895107ba0f941a0802506ad00be490803f0c6a24c41928923005e092c3998137126e075c249402f804624cc3f788bf12620144004802f0db200ec04682e3131e173c11186128077008c499800900a224c445f87ef005e1b64490803f02620c9424580cd0c5e082c5988b1d0702062443c86bf1476147c5b4847f09fa311c01189330012014449888bf0fde00bc61989bf12420df43da86d912463304681803f02620c942458d35192e08140fe867302a2227c45080d5079a234450189a7187623140cf8527189e12540b48a490446000c08f8561037e097c6af80f7007503362c880cd0302054406a88af11c626c2066c921007e0c9424584cb0de61d5412f822307da22dc4508041026500ee0d785aa805f248401f8131144224cc3178325091604541e083c9010e088c017808d05c6272402b85cf01ba075412f834707ba1bcc3a7885b12a2162426f8590805f248401f867302a2123c1cc806b00fa06fc012803a80472484098893109ba008c39889ef03ae2402011c051126218d431b8cc10c5e082c5988b1d0702062443c86bf1476147c5b4847f09fa2abc1be813105ca325c0118921007e10341018a4302620afc31b863512620c94028848b022a00243f781c7039612540a3875d0792088c01786d9083e07543a7875501ae097c481831e8047008c1ba835b1abe243464183cd0199008e68281e3083e33041058b31163a2a6c1c0818910f21afc51d851f12422da423f84fd007e103451084dd04060f5c1be832505ca311c69a8c97028e00bc4e28bab079a075427980b70e7630f43748621189e189c4458603194632e448486d10fb6357c23086810a560aec011819a83c733041058b31163a2a6c1c0818910f21afc51d851f12422da423f84fd007e103451084dd07ae0df419282e5091604546238d35192e04344e282c9175602dc39d84f3187a1ba43108c4f0c4e222c3018ca31972242436887db1abe0d6c34085190a561d740d783d1014a0d0418c41cb881a0afc1ad837906fe2434338870c838f103415f8203064a0e2c1c386710f2215520dbc2291abe17220d8c625032906ae196837308a606da0d4c933118a19cc3758588824f12dc30c40d9923a0dc2028c0510c4a0654491405180a2057c491405181b2049c3fc80510aba24c449988bf046e00c4490832900920d14496823d007e056c067899d0a9a248c48084470242) (ReplayFast.packedGroup 6 0xc0108931068a1fe4460897904420b42013c93300a2000c0108923119e24c401182750ff223044bc86a50d462484496803f0bb209940a240258ff2230426289790046235c46f888f001224b401f8025004e11cc01684db105e0a2c477817310fe21ec33a824f040a16f411988d0806f0094499402d8c6a18dc423803514fa061a013c92d007e0cb41a2888f0e520b44140827f04e6098c477862f021e11b2012c92d007e0cb402483450bb2057452b828704f609cc0fc8055085e26f409582be8047000c498823d1259008600180510842088408a848b0786248c010800300a2248c04489330916045411084210ab60024498834500920bb440e808f0ade007401182750d4609d4047837512e21bf435287430e9605e443b827d00fd008e01186e50c5e29b418c4023884205ec0ba81310f1209f41f588d90a2d008649086cd109615ac2df83f912ea220c22182831461007605683188007000c31281951245000e001892302bd000e0118921125a00fc001812d026204ac0b989311246247409140039242008c0128933125a00fc45f80510916223c3fc80090672000c12587330e6a009c20989df14aa248c0108575003a023417187a505aa097c3a884e904ce254431186e0804324840018023004a24cc496888f0012014401388ef0c5e1ccc39a841314aa22fc61987f9188e34d401080230ab900863168c83163a21e417c86bf03122cc41c08a3b0a3e24cc45f89df19820b941be84a91a06325c0188bab12462abc52f87b508e2189c301802d0042060401b402d963a21e454d82f90d7e06241c08a3b0a3e297c4df8c831242325c4d6895d0cb61b6c6518c3b1972313c4848a490da208a4328846f1a12347c6968505084e07644ea84e11a52197c180802d0bd500de58e887905f21afc59883811476147c5d58a5f155e248c6418d03192e2da41e68c3b069a313c6518cb912121b44328803718ba040407789a70e72149429d8567049e1adc202403799062cc4490803f1a062a6c58e8c97149208a42378d091a3e34b4282842703b227542708d290cbe0c042f58a1509e6291c37081a70d4628a2016cb691291009e12587f9126622fc496803f0916223c52188e1040a101c013801d011a0b8c274802c804f24b401f8a43040a0ce412580910e0e19cc450886310ba2474491400380460144245888f0012009c49080251266000c011888f004a24cc4968075018623e445f8921007e01442458009142e211c018865d08ce14b43b1839908e61aa401b4003804622fc0288009000618b2013c08d05c600da001c923111e24b403a803f0062000c0c0889f0925000e4968075067200fc00181850ce607f42c882950106009c1aa4003925a01d419c8933117e00fc44f88a10732035426c807d1326000c49e85911426261a01bc7a50c2d00b63d2899b05a900964908023005e27b4011800900a21fe44478921004a00b4498402f8496255a016c5d9057e0ca43e0892d0226255c0168437048609241aa875504be088c45b89bd01f219c2016c92d06720c7a012c55d004724b449180230c4a0652011c92312620094491802302bd009601288f30059009602888f3004900b61928921007e247402b8a6e804b122c490891d005a25cc339802503fa155c209809a804b24cc26e89ef0e620092016c921123a00fc1928115005a02b453680ab01521abc372802f0256103c0918839006e24ca016c921007e00b42ab893307761c3a012c67312e6122c08a8025021900de3738556805f053c0bd86d911dd00b6490803f06760c94209814f025a04ac09188390dcd009e12f88b6804b122c3398161028e21ac1af808f14c61be2011c931064a01440048921007e00bc011808d05c6173c12f80ad004a075c480402581161302011cb1d10f218bc10586bf03122cc454d83811476147c490802f1756297c4988aaf004624cc3f788bf1a060df431b863505ca345462380510012325c0228413081210440128c330f6a26fc66080270e560e9c4868d25190611c431386030c9a10ac65c8ca31126196c01b86da804f2c7443c862f04161afc0c48b31070228ec28f8921124600bc5d58a5f188e008c499800900a224c445f87ef008a104c2048411004a30cc4df8423049600fc192848b022a221439883cd1876313c013821903fa0f1404c8266804f340c20989330fde00240288921117e10242088025084633041728c9706fa2c7443c862f04161afc0c48b31070228ec28f8bab14be30cc3da83cd1876188431386030c6a12bc125841f015a00fc0988637064a122c08a8d150ce6009c20884090826340c01f8d35192e081412d84ab0316316c07f81d703a6292442a88ad03ca357c01d8d250ac1009e13380270ce60b7417081e50da6074c0ac88f7005219ba013c02704be00b405e814905722154486402d8ce623dc07b81bf000600a4016807d0161009e31b8635192e0c4c16c85cf076211cc69280350c9a320c288834d087a0502012c0ad126604c431783250916045432280250e561f5c01381830ce608641e1807b05ad009e056803f0c5e05ec13a86a314fe23dc0b68063044a1cc440c821f00b1009601f848b022a0f2404380270ce609d40ee81df091e1a8c47b806d035203fc0df81430b120094014825f06ae0f7203dc3df068e121a02cc25f05ad01160178921007e)))) (q (q (ReplayFast.packedGroup 6 0x2cc41c082e51906340c5d58c47192e2da41e68c3b069a313c6518cb912121b44400846f0452007e52480f10202007c0224031955e010449989310016248c0188051924224b401f832d0fce04c4096812b09b607ac373891d024500c60208933001624c4490892300762cc41728c97125a0df46198bab163a06240238a5f0f6a311c4df8381000600c41e68c3b0c42189c66088cd007e0cb43f3888f00a22b0c56080f30b8e1b5c2f8805d15862b040728935035e1eac015802d061602cc3d0405d80ba1ccc2578035150e075c3c0820680bb24b401f8075012223845098a4680a3311c6278b69166224cc4668c33125a1f9c54d8189163a000c6b08d35192e13e427988971116328c1638a15020203bc3b480510de216dc0b3884301fe075c156405181de040449988cd0a661e2c28a403b807625c423a8575095d00b61b98106801724b4490893106520b9458e8189008224cc0018923008e21e400582f90d7e182c5d58a5f05b6340c6b08d35007e2da45578cc100a2000c4988921155e0ca449180410312311c6b0802c80a30144598862f112a25c452880ad0aea15dc1258733149e01662098055923a04da028cc8315360be45b98d15188e325c1c08a0b016e0d342388ca30c4e32e430189090b921b441148d1d01e2194c2798601104e03cc516404f8c5e2254528402d99822c7454d82f916d2248401f82e51266011c43c800b0d7e182c5d58a5f05b6345469a8c9718661ed44df802d0c5e2254372897114a202b42ba84af10ea27ec1578886805b2cc41c083cd1876313c3108627009e13cc016404f9a0624cc64b882701e6280c4d38302805b340c3018c3b189e325c078888b194600b4485404b92421b8435186c500b900b66818933002e03bc513802c808f21e417c86bf0a3e19a45988a32808301044964045948e13ca020c931064a010412486b0808300c44988003126a1a04101893506b6190c0cc8162806b24dc4cf403180621b2c3128125124500c64968031041a248a018cbab163a21e417c86bf0aa2297c1be82e50312000c5bf8c471ac2325c5b48b73156e02dc39d8035188e2eac58e887905f21afc2a88a5f16d22dcc55b873b12420df405b82e5031224c4018853116fe000c6b08935192e00bc4918aaf00762cc466083811472274461e80f1189e18844458627194619044848309124200bc1018461081a00fc1928189163a223c6238d35192e30cc4ab859101f60924512846f05d61e4c684835b113a34145288131038e0e9407c816300ee0fec0208554806b30cc61d86210c4e248c6608c47189e24cc5b48bab1a6a325c3348b31006a0e046518a39112e222a01ec0ad01521a8c01b403b939e18bc37a87fb134500de490803f065a103400480910f120dc201acb31070214c46238c9716d228e444b82c7155e03ea018c03107e2248a018c031041a248a018c92d126224840188a6f000624d4241832d007e00ec49880310006062458e8d6105ca2da44918aaf123a00dc43c82f90d7e15442988b7f16e62e2405f837d188e34d45d58669156e330405b873b006900ee4998293081a137449186e1123a251402b83ad0cea1e2407e804f037e26dc27880e300820384251838507221f740c8804b125100de490803f065a24d42418293081a13741d686750f120e5402784f0806324b44988921065204c40018935090600dc0018b69163a21e417c86bf0aa214c45bf81890c5e2cc41c08a3b171202fc005860d05b60bdc05b82e51ac234d464b803b000624c45b48c47163a21e417c86bf0aa214c45bf81890c5e2cc41c08a3b171202fc17b873b0016183416d80b705ca358469a88cd006233045578bab006900ee641834d08e2328c3138bab19722c745988381031228e46238c9713a203c41148cc10b9100de499846306b6076c101840d09ba11842518961054621a439883fb02c6272441c8033072500d65988381188e325c51c89d1187a03c462786211116189c65182c7186603ea018c131124224d4241829306b6080c2068461038e0eb4025892307960e940eb86e1044603fc2d3857d0aea1e0c0c3402d8bf21962013c94107f100961a2842104422832011c155031603dc10281ed037100861028268801300fc20681f91421000e028848b124624c400180090d9a16fc42580510ad60fe4176811509c5002649080030062014400180210ff2248c49889210046009c1a2803500a2000c01087f9124624c44908023004e0ca4004862f0262009402882751242008449189310652008c001834504220024098802d12622234001402d803a1b54351802d0d9e1a8c3fc88bf125a030401f88f7113e03fc209858904a21322016c9330bb21f0415f85a300790096084802512f210dc45f8121126600b401e403589ce136c48e824b082624b418c8a57007e02a40fb8789029d00c630f80c1126500b603485a2804b04244988345098e011c2fd8039004a109420b827b04fe11cc03282d70b7603840f2824f03aa27d4128402786520bb40c28181086e048401e4025903a0bb413f81768047000c49080c700a2000c01089311242008c3fc88c112f200dc01080510006248c4988345124200940568031024e285a012c0251242009c001893100460d14496832d0e4a000c491827500121abc31a8637108e00b423986fd006a1d1c0c3402d80a2) (q (ReplayFast.packedGroup 6 0xc289802b117e06743bc8777044a155c2098923008724c4537892d007e0ca410689ff123a072426b81368057320c0328513163a21e45d5807f0f721afc2a88a5f18661ed4238892d0a622dfc6238cc1031234d46b08923155e08343348b3107022da41e68a3901f60d3461d8897009900966b08c830f6a11c462389bf00ca14c458e8bab0006062469a8b3107020f341a68c3b189e00946818cc11906062464589971a4a349c3e183e7015e210c48f89d116d228e2012c46516d228e2011c92d12ae1034494837b048620e43c48628802324c400180b9065224b400882590f5a248c0118003017224c403b8041023220840e481ae804700ac4964011925a01b458e88791262000c03280b9065206245bf80770b52135408c825f049201f44918aaf0dc2152403c86bf0aa202045988aa51476008c008819d11d2010c01287790eee1a2c11882250d321a4c0358557128a172c3554011986624b449880111a06320c1be87b508e22c7403c806516d22dcc5c48d610a6233040c48d3516622a9403d8c3b069a0b94318860316622a9451c8531188e320c5d5820d112e03ec645844f194a1f64544408192461524370854709861e5428088aa80ff2c7417c407d925a000c23488bf09060b1422a81ef094e19f203dc9d90c1101de0328003015a240411d86cd04b901b6032851280d7248c2a4824e80d324dc2bc4065926201944964067943208c2032c00307fa02e202ec93511d211da02dc4bd0696045c04340139432004a005c00b07b61e82029c3211372232c3ef404d991a113c65287d90c7e1722022c2a50b1100963e9856b08621b341c688e90a921b8448c8541004a1ddc40187190e6607043d381a30b5d010e37187d0807b0da4499402589f616d41294011926a0044121840d04060c9449a846106b6276c14f805b009a20e43c480f9069e0e92011cb7f0a6222c2010c93500221eac3214011881a1184101835b113a1a7a001c0030bba248a005c7a107c22a62001c03d1246000c008800b008624c40108053117e04bc245892d0a121cb4201803f00460cb4123820504c6011402e8025024a1fbc1fb886710da217c46a84ab0446137c4e040459262000c49683fd048e00441968023007e100c49180530016122c01e87d70eea0112010c69d091608842ad836f0041014e49980430016000c245835909320f4408a875d080204bc0088931012624b401f8023144212942508323127d010e02185dd1245010e4988011000604bc02182ff1259010e4918043000604bc01e80650fd222fc008879f139a20ac496872d040a2544468885f123a22ca021c00300160044021805300ba248a032c0650c4a065449140659266014c001800b00860044491893100bb04bc1c48329138d014e00184010016122c01e8011125a00fc491893107fa0cb412387f9141e05343f680458ee60894012812480870d64245821907a625ea012c0030942129409781d70d9a0412005c00b0bba248a005c00b000600444968023825e0172005c931008624b4001824509421294008832d025e100c01f8a211246057c54d803d004a1b843cf8d5f001634540c48b1d08320fdc0328cc11266340c5578435091a014c0338c330a12008c0858181008a0ffa011c2e5192e320c5d588790f721afc2a88a5f0f6a11c43138603188e2dfc3d08255156e0d3461d8ca3197224241f7846f0452225c5b4802280cf0c843ef81cf062e124c1d486cf0839014e2b28111041d010e01e892300a623044968003048e057c3cf800b025e0fdc0208085121a244c4bb8635008607c424b80d880cb04bc1c481530f8224741ec87bd05421c8c21b82008017000c0978011125a002c02ec2ff1261002e496803d11ce000c09780110f3e157402e893304060e24491815f1262002c13587f90052027a02ec79f046d002e194800b0e190116035839a807b24d4001892d08320dac498402d8dc21a8a012c61d0415004649089230ad61b34249400b88d218b2001c0030c4a17cc4914003801600f4491800312620d14008823d1259004600e89708007002c01e892d1262056c11e80a9000604c43c4821b03ee1b0c1f58a56800700f4496800b000624d4498804900220d141108025043a1acc0168362807b2484491820c806324c4195849f063500861a280491379004600189350042120c498800b0f360d1411084210022248c1068921125a056c2b2823d0e561bfc01840238556256a010cbab163a21e4491820d05f21afc2a88a5f0f72248437081890016000c49a8c97007a24cc68187e7125a30cc14787b5126233040ad80cf015a2404251849f12e21a943518b31070228ec55b8c3b103618840108c331756062458e82f9070228ec55b8c3b0a622dfc524850713a22da451c40218bd226ec054892d065a002c11e8049000624d41a2803f051e340c4998d611a6a325c2f48ca30c822424368880108de08a446684830f1e1e6439582e700461ff45158020807b248c10689210dc2002c498892d02b608f401e40418192032c31b89fe807724d424f845d13c100c6033842e8017002c31285f3124500ae49a818f0055002e00589230419002e557803105ca325c6418921008224cc005837d18662eac58e81891536000c491804714be1ed423886271a0600ec5988381079a0d346518cb90582358469a8cc1163a) (ReplayFast.packedGroup 6 0x274461d86e9142a322c29780a08017000c4918549000a1b8436e88f102ca1d4c032858312620ca43f3800b0042003405689010d9e1994331879d0f9a04742b686d7038206d40d987170976030410285870b110036001800512460e7c498806501720034251849f0a921b8436e800b009223c445c8329125a00fc11e83530a9a0d0c00a84211066004403a80330679003603280050042000c2a486e10b0602e4009800d000a000c03285490dc21b7448d800a80431f9c43d888910ed003605689010d9e040a005c5830fce223c3e9887710fe0342002c003001600141fa89230ee208942b8862b0375002e4968005000601941fa89230ee2089449886e114da0cb448e803f0f46116400586a112d61fcc26d84130085002e1fa8771044a1f4c2a486e1119a159c0358577126e172c25c85db03ce136c2db86cf10f60bd2003c1d308b100164988005004a001c001802b0171001e498800517560624557871d00ca248c056802512e22cc459c8a530dde2c741c08a3b156e320c35f855114be000c5bf8531041a008444d813f016e11c40058581005a152437084210fde35846608d151a6a195c3e9800d047627e4153813d05360c3c18880f5000e034c4f7892c800f340c32a8c8b149224b454d84210652062401f808b16d20c9c0038285042e1e82012c92d190624c40028bab00ca0624491820d1536000c05c8077015a267c3658b1d008e297c012800b06ea1fbc5b4807f16e62b24598838114160d346b08d150fa604f436786e113f20f6443086ed05f60f5405b8471198234d40eb823b0a060c4409880411a0619546458c47155e02a4194803f01e2022c2798ac1009602d42dd8197020e264a020c3290d02118432185a30e6206940fa81fb0ab202ec17e40258006001449187d3188e2abc5d580ad00ca002c3f78d611982320c68a81891a6a2dfc29886e1041a267c564813d07b227e436586cf166204fc4308b1d00fe1bb41c0804705f628ec52f8ab7069a02dc23880251262001403b831112ad00966818655191600846278c3316d2046a010c189187a27644e8400580160dd4010855b1262000c05c80210842002c3f987f106ea0ca4491893702be00b42c085490dc21f4c11d89f9023a0a9c3908661037e00143b4805a8043311c032800b0fde35843f987f1198224c41948c831a2a062400180b91a6a24b4619837d007e009408a8021175607845b48d030412248c49b86e10a921f4c334815f13fe1ab401a86ef005a1604598820b056a218436784b1163a025c5b986ed0ace01bc1c08a5f00ce282c3da849f09460d3461d847100a6313c4fc86550b822624645402580ca248c00587f30fe224dc3778b1d00061f4c2a486e116fe24b41be8c330fde062405c8931175619a40af80470ace297c12e80250946127c49683291016202414f8607004500ce13b826280571cac2ad4011807e18cc095891d1229002e496800b0006019405c893112460834334821d047a00fc2a486e10fa61084194854d02b602a405687310f1200b44fc829b0222022c469400f802a2604030400d92620ca403b8766801724c419480650a2624b401f8923001618bc2a587b10a3a136c05680588017248c03280030a26010400588bf033a06343bb863509b6104c021400b9262019400180b90022144c0158923041a01b46238c33163a2abc5988aa5125a0f3461d8c4f175621e403c86bf031228ec28f8a5f19060d345b48a9b06fa1ed423887d3093e128c0118d03022a121466083291a2a34d46b0800b082a01cc006800f049202ac360803308da140c0b88341059a0b14035807b0946127c21d845b037a1c04038845880f704844648a5d03fa19546458a4908ca04045238a7480e7000c4918065017200446238513163a00ac4968c331262127c2518023175621e455780790d7e06245988aa51476147c52f8c83041a0f341a68c3b00da358469a8cc106fa002c36c86ed189e1b843da84710fa6340c01f83291a2a01ec03980ad12020c44187813d005a27e4367888508da0bec04586b3020e28fc32a40739262000c03280b900f610546238513163a2cc4552820d079a30ec6278b6915361524641837d175621e403c86bf031228ec28f8a5f0f6a11c43e98115065201f412587330bc622141a082cd0d6601cc19a81b908b60724052803500de12c203ec07b082a1b64172803f022a12142898b1d1756128c24f8c471982062469a84230522104c510807d0bc622141a086b3014a116c19a407d9ac221e403c86bf154a28ec28f8a5f137e320c3d581af066a041c22d87a111fe01362798a491275002e627800300ca02e44988923041a2da454d8c8306fa2eac43c8aaf00f21afc0c48b31154a28ec28f8a5f0f6a11c468181150946127c66083291a2a34d40268249015600cc2f182cb058a0e0c1e384390242232452e81fd0caa002c6458a7508c901360018065017224c4491820d16d22a6c641837d175621e455780790d7e06245988aa51476147c52f87b508e200fc24284a3093e0ca469a807b00fa02b4026407d85ca21e403c86bf03122cc45528a3b0a3e297c4df8d03022a121464185190706021c3db82cf00161acc0398a7509e606e444b81071916265c179891e80f711140e8406d925a00fc19486330256136c537891d035e04ea026c23b005a140c04a402b80ca))) (q (ReplayFast.packedGroup 6 0x34b400340099a6a17b2003cd350a0900166b085fe800700344954001926200044998003000a24d400387f9097e03b43bc822500121fe4496840d044d00260018005126a001c25f87790ff203b4472800112662594004802f08ce27b41c48014801300344914007800e00044998089000a0024001805c801324b40078039030a000449989310652001c08a8923040600243668027109616fc0be802913c500260028935124600243918001126610345b48a9b03c20824641800f002e311c1be861b08e2006400d87a1007206140c483d71abe33046828bab0bba00444b88b1d012e2cc41c08a5f079a0d3455784f301e2322c4cb8d35025e227c42040099906003c00b8c4706fa186c23880011266006c00c802f1262062400383d71a2a248c0028d5f1a0a0074000893300062594101812f060e0d641358009079e05fc14b8012803b2da40f082090dea2cc459c8a53012e2eac2ee8a5f163a2eac54d8b690f42311c6608d350dea2cc41c083cd069a195464580f1155e13ca007c00f1259005649883290e1a24ca007c0011266080c2068931000e000c194800f06ea0e840a387c1037d003e49883291266259429c870c801324d4346840d0745001e0028935000623a449186e10a921a2c003816b0ff212fc076816f0cca1de41128068800f001c00080c11265001e0018005126a248c0f08c47000224cc1eb8d1511d21b841c6875f12be20346418d5f198224c46828bab0bba01fc35f87b90aa2186c52f847118661f144df8d3516d2196c32a8b7313ad001649880051246003c003800d125a0cb400089330146103401f81c3040a002434080030ee2102c1128859123a0312003c92d1262007425180011266003c00a868103b604541ad84850eba248c001832d09ba00fc20681af0e6216ac165834108f61254052800714421b342b586330b4900760008933001e1a044968931065a137429540158362248a009c3d10da5004658e82f8801f248c0028931000224cc001800f002602a4480820d03ae1b2c0088311006e24b2008c011019e24b2009c003000a248c007801102b624b2008c8f102de1b843b8850f0fa6223c38f84af09020d2409c811f0e222a12007c92d000224cc1ad893103b6248c24184dd001e0044251815f12661034196835b03b611841018961007a21a400383fb08b20d0441c801d0059004649880011266137400786e100060ebc498850d068e0b2c1a080070929003e000893301522404398878903ae1b2c4f7400790d2001c3bf4005800224cc498892d131a24cc496820308c2255c206800480171c8c37a4005807a20e2000c0010d9a248c2b585a7047100060028001001602b400187450475003636586250249002e4988001000a092c19483450b550016000824b0006019405c8931001600143f3888f0e661cd4496803f001a0024491800f119a1dc40f9822510ea176c3df8205105a16b2007c00100ca1ccc49180050fce144c007841310ba010a007c065000a1f9c2898b1d001a248c056897116620e041e68b691262000c03280b9000a000439a87e709b618d40ff8d610022128c24f8c47186630ec6278c8300162eac0c48a9b001a248c2898b1d008e297c1a68733111e29542a2892d06fa1ed42388051015a25c459887d3049600246818aaf198212dc69a801f191632943ec863f12120b04368880108de113c11d802d0f521cf462e8a1509e62b0453880f3016a003c36b86eb0089004603b800d80ca0014496803f00021ccc39a888f000602e4498800b0fce144c00688cd12461dc40f9822510ea29540e485db0f7e24741028413018a20b4103400d80ca00143f38513125a00fc00084b70496248c006841310ba0152006c065000a000c05c89310fce144c491892d00a2160c000824b007e12dc25a81190946127c3998735111e136c52a86350aea1ab437089f9006a00b436784b10ef6172c07380e9081211ac49f858b08b6017a000c00500060194000835d12461dc4112888f14a10026496868100121cc2000c92d00ca00143f388911262000411e803f1246000c05c83290016223c028800d00ea0c6c0188263094609f413d8289001e123a006c88f03410006001800500ca02e4491888f0bde004c28789cf03fe24b403a803f0fce21dc440893100a22884251849f0e3e2704194800b198200040558311061e1b9c048826303ee0a6414e86b308da0054052839b08f2116c03184508003311c03280051866248c00182f116622a6c3f3888f10ee220458e8381017217bc0098931001624b41e68c3b189e2da438f80750a0601445578c8306fa2eac0c4804714be1ed423889bf0a1e273c0ff8d61093e128c011887f007e1f4c08f8583004234d44788a790dc2152434885f5092200340c08559035a227c1cd81a5006a03dc117800115290036641895d10860132005c005000617c400589230ee212bc00180050dc21dc42f8835d126e08941ec400b800601940c480051906248c005800d0a921b8436e88f111721f9c00889010cca198c0608a6b10ba20b42c440118312000c002892312620194005824b1906003419483450b5500360f0839f16622ce452986bf0aa223c40b2875312be17c42988b7f1a6a311c2878733005e288c6198cc1006a340c6b0837d17561b2c30d8a5f163a2da423889bf07022dcc51c865b05ee) (q (ReplayFast.packedGroup 4 0x249436f8817094615fc18881d7007e005a003c92b0dea200c27b400592560004492862f0006092c68a801b0a622dfc496837d18662cbc5d58c83126233041238923155e0054226800d192e15441728a5f0f6a14d4002892b0002013c4924005926634141eb86030c9a2da43b289a911261e5c484883f000e00240ec800500161472001c92b0002249436f892d0c5e24c4001892b000224942a38019003a248a001c93312460cc4001840d14ae24b401f832d14de2474007401d925618bc027873313450066498892d1246000c396803f066224ac00089250c5e21940fb8018801f24b42068193001e052a00dc92d003624d400e864312621eac4ab401d92560004492801d0c5e24cc02787331246268c2a3401d803624d4496892b0002249449583330c5e19e200dc931125a24ac0008925003618bc4ab854b100620144d18922803724ac0008925126618bc3f7801d12560004492892d12661fbc317854b048a248c2af85dd007e006c396401d8dea1ccc49189a30dca1dbc2fb401b8806238400cc03f1256000449286e506720494536891d0d6a015c4d981351061005e499859304c20ac4157886907390056492889512461ecc3ad400d801a08fa009c9250c5e08aa008c92312420cc4493400f925a03e41c78156801b113438e8a04800f) (ReplayFast.packedGroup 2 0x124e00444958001125a000c492862f0dbe24c41968a6b1221000e49580010006004c4914003925624b400089250006092c3178895000a24c4123892312de0cc4003892b0002013c49240079266001c01d8933126a0d6c196892b0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008000400900000840000000000000000008000a400000410200040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008000400900000840000000000000000008000a400000410200040000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008000400900000840000000000000000008000a400000410200040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 45, 52, 58, 82, 85, 87, 103, 178, 183, 204, 207, 218, 235, 250] 0x40008000400900000840000000000000000008000a400000410200040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j3.mp hpred)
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 89 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
    exact (j10.mp hpred)
