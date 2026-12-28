import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ca354648c5)) (.fork (leaf 0x1c61ac33863) (leaf 0xc8589310))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1aa2644a893) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ee35c698c7)) (.fork (leaf 0xf61dc39833) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x15222414809)) (.fork (leaf 0x15229c52889) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1de33c4784f)) (.fork (leaf 0x1d21e434867) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x14227c4b88f) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1d639c71863)) (.fork (leaf 0x1021f43a86d) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x18ff1862e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1da344668c5)) (.fork (leaf 0x1ce1bc34867) (leaf 0x124898))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x114a27)) (.fork (leaf 0x13e2744d893) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ba3546689d)) (.fork (leaf 0xfe1dc39867) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x20230440841)) (.fork (leaf 0x17a2d452895) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x3a43c86d0d61a630849052)) (.fork (leaf 0xda1942682d) (leaf 0x12b826))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1c22844e891) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1de39c71867)) (.fork (leaf 0x19a2744888d) (leaf 0x12263d272))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xb8569236)) (leaf 0x1fa2f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(low h 105 [107, 109, 97, 121, 73, 41] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 2 3 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1b232462889)) (.fork (leaf 0x1ca1d434865) (leaf 0x122894))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1c23646b899)) (.fork (leaf 0xfa1d439855) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xb215422815) (leaf 0xba16c0e81b)) (.fork (leaf 0x15a2ac4682d) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1c234467891)) (.fork (leaf 0x1d61ac3184b) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x17e27c4781f) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1ea3b472865)) (.fork (leaf 0x15224444809) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1ee3cc738e3)) (leaf 0x3e85f0bc1762c84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x13a26c4a81d) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x2023846f8d1)) (.fork (leaf 0x1021e43a859) (leaf 0x10e615428))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x2023e440879)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xde19c2782f) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x6a054)) (.fork (leaf 0x16a2b4548a5) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1d239c728a9)) (.fork (leaf 0x11518f) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xc157b2f4)) (leaf 0x2023045c8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(prev h 4 7 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ae33c638c3)) (.fork (leaf 0xea19431825) (leaf 0x121812))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x16a2744a815) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ee35c4b857)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x130830))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xde13c1780f)) (.fork (leaf 0x1762b4558a3) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1a233c668c9)) (.fork (leaf 0x1d61ec3686b) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1f23dc798b7)) (.fork (leaf 0x13e26c4b81f) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1d2394718a5)) (.fork (leaf 0x20220430841) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0x1de3ac678cb)) (.fork (leaf 0x1722d454839) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1da3346288d)) (.fork (leaf 0x1ce1bc33863) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1ea3cc71873)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1c237c6b89f)) (.fork (leaf 0xfe1dc2b837) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xf61ac2d84b)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1aa34c62855)) (.fork (leaf 0xe21bc2782f) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x85)) (.fork (leaf 0x1c62ac51883) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1de39c53867)) (.fork (leaf 0x19e2444788b) (leaf 0x125e44274))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xbd5732e4)) (leaf 0x1fe2fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(prev h 3 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x19e3346584b)) (.fork (leaf 0x390360680ca18822024) (leaf 0x123896))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1da394668ad)) (.fork (leaf 0x1422644b889) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1c23646a859)) (.fork (leaf 0x103175) (leaf 0x106e06262))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x7e0dc17827)) (.fork (leaf 0x1822c4568a9) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1e234466891)) (.fork (leaf 0xfa1b435865) (leaf 0x12a824))) (.fork (.fork (leaf 0xd212423809) (leaf 0x2023e4748b9)) (.fork (leaf 0x1822844f899) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x15623c45883) (leaf 0x11e635270))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xb4561234)) (leaf 0x17a2ec5a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1be3446784f)) (.fork (leaf 0xd219c32849) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1e63ac728e3)) (.fork (leaf 0xfe1ec3985b) (leaf 0x11161b268))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x1ea3545a895)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xf61dc3a873) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1f23a4728a9)) (.fork (leaf 0x12e25449883) (leaf 0x12de54278))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xc4d82302)) (leaf 0x1c634c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(bitC h 57 0 1 (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 1 2 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 5 7 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x19e324638c3)) (.fork (leaf 0x1c619c31823) (leaf 0xca58d240))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1d638c658ab)) (.fork (leaf 0x16a2744c895) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1ee37c6b897)) (.fork (leaf 0x1e61ec39863) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x13a2340e80d)) (.fork (leaf 0x1722a452889) (leaf 0x1646c1298))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1d21a432849) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1ea3945a875)) (.fork (leaf 0x14227c4781f) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1021fc3d86f) (leaf 0x11562326a))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x1be35c678c7)) (.fork (leaf 0x1822e45a8a9) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ba3446684d)) (.fork (leaf 0x1ce1a433847) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x2023c4748d1)) (.fork (leaf 0x1762744d88b) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1ee1dc39867) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0xde19c27847)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1b235469855)) (.fork (leaf 0x10a16d) (leaf 0xf15db256))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x2023e470881)) (.fork (leaf 0x14e29451883) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1ce38c63867)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xba56d236)) (leaf 0x1822fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 49 [51, 17, 113] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(bitC h 53 0 4 (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 2 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1ca1d432825) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x110197) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1f23646b859)) (.fork (leaf 0xf21d432855) (leaf 0x105603262))) (.fork (.fork (leaf 0xba15422815) (leaf 0x1422741081d)) (.fork (leaf 0x15a2944682d) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1a233c48851)) (.fork (leaf 0x1d61ac2582b) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1ee39c5b877)) (.fork (leaf 0x14227c4e891) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1922a444809) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xb255d2b8)) (leaf 0x1822f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1a233c6588f)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1f23d4798e5)) (.fork (leaf 0x13a2544681d) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1d639c728e3)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x110619268))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x1da3345688d)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1021c437869) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x2102202402803004)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1d239c54869)) (.fork (leaf 0x1a224447889) (leaf 0x12be50278))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xc357f23c)) (leaf 0x1a631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(prev h 0 5 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 5 4 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x19231c62889)) (.fork (leaf 0xda1a432845) (leaf 0xce595242))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x16e27c4c897) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xbe15c0f817)) (.fork (leaf 0x1d62b45588b) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1a233c66851)) (.fork (leaf 0x1d61ec3786b) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x13e25c4781f) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1ea39471865)) (.fork (leaf 0x14624c41803) (leaf 0x11862926c))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1d239c728e3)) (leaf 0x17a2ec5589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1da3344684d)) (.fork (leaf 0x1ce1bc33847) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1ba2844e89b) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1be35c6785f)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x10d613424))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xd219c32863)) (.fork (leaf 0x17e2e45b837) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1b235462895)) (.fork (leaf 0xfe1bc3582f) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xba1442684b) (leaf 0x5702e)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x10d18f) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x10aa13) (leaf 0xbf57723a)) (leaf 0x1161bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 46] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 4 3 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1d633c6588b)) (.fork (leaf 0xde1a433863) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1b22644a889) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1c23746a8cd)) (.fork (leaf 0xf21dc39837) (leaf 0x1328b4))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xde1ac1782b)) (.fork (leaf 0x17a2e45a895) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1e6354698c3)) (.fork (leaf 0xda1ac2682d) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xb214424809) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1822844e899) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1de3a4738a7)) (.fork (leaf 0x19a2444688b) (leaf 0x139842))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xb6565234)) (leaf 0x1fa2f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1de33c6588f)) (.fork (leaf 0xe21a433829) (leaf 0x12789e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1e6394718a3)) (.fork (leaf 0x1021f43d875) (leaf 0x13583a))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1b235c63897)) (.fork (leaf 0x1e61ec3a873) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x14620c11803)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1de3b4758ab)) (.fork (leaf 0x1a626c49883) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xe619431823) (leaf 0xc6d8623e)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 1 6 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 6 4 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1aa33462845)) (.fork (leaf 0xe619c31823) (leaf 0x120890))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1aa2744a893) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1ee35c69857)) (.fork (leaf 0x1e61dc39833) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1722a453889) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1d21a433829) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1be2844f897) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1e639c718a3)) (.fork (leaf 0x1021f43a83d) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1da394668c5)) (.fork (leaf 0x1f22e45b899) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1a23346284d)) (.fork (leaf 0x1ce1dc34867) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0x2023c4778e9)) (.fork (leaf 0x17627c4e89b) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1fa3746a89d)) (.fork (leaf 0xee1cc33857) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xea1942a845)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x2d83b03e0700da1a83204c) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xb613425843) (leaf 0x2023fc70881)) (.fork (leaf 0x1822844e821) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ee39c71867)) (.fork (leaf 0x19a2b44e88d) (leaf 0x12363f272))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xb956b236)) (leaf 0x1fa2f45a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(low h 54 [53, 56, 50, 62, 38, 118] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 2 5 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1b234464889)) (.fork (leaf 0x1ca1d436865) (leaf 0xd159b244))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1da3ac728cd)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1b235c64859)) (.fork (leaf 0x1ea1d439865) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xbe16c0f81b)) (.fork (leaf 0x17a2b45288d) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1e234467891)) (.fork (leaf 0x1d61ec3584b) (leaf 0x1298a2))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1ea39462865)) (.fork (leaf 0x15226444809) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xb155b2b4)) (leaf 0x2f85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x398370680ce18823026) (leaf 0x12689c))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1ba2744d81d) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x2023846c8d1)) (.fork (leaf 0x1021e434859) (leaf 0x1348b8))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x2023fc4087f)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xfe1bc2782f) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x72064)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1e23a4738c9)) (.fork (leaf 0x14224447889) (leaf 0x13c848))) (.fork (.fork (leaf 0x10218428821) (leaf 0x11e88c)) (leaf 0x1a631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 0 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ce35c638c3)) (.fork (leaf 0xca18c22825) (leaf 0xcd593242))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x13e2644b893) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1c23646b8d5)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xe214426811) (leaf 0x13a2540e815)) (.fork (leaf 0x1762b45588b) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e2344678cd)) (.fork (leaf 0x1d61b43582b) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1be27c4d81f) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1da39471865)) (.fork (leaf 0x14622c41803) (leaf 0x11762744c))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x1ea3cc6a8d3)) (leaf 0x1722d44c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1da3746688d)) (.fork (leaf 0x1ce19c31827) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1422744d895) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1ee1dc33857) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1b23542c855)) (.fork (leaf 0x17e2e45b897) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xde1ac3384f) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0x87)) (.fork (leaf 0x15a2a4528a3) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ee39c63867)) (.fork (leaf 0x19e27c4788b) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x11d80a)) (leaf 0x37c3f8600bf16c2b84f03e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1d63346588b)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1422644a889) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1f23646a859)) (.fork (leaf 0xf21dc39867) (leaf 0x10760740c))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xee19c1b827)) (.fork (leaf 0x10e1b1) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xda1ac3282d) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xb212422809) (leaf 0x10ea1b)) (.fork (leaf 0x14227c4c821) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1d239c718a7)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x11f637270))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xb5563234)) (leaf 0x17a2ec5a83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1de3446784f)) (.fork (leaf 0x1d21a433865) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1d6394718a3)) (.fork (leaf 0xf61cc3585b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x14227c4e89b)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1be3646b857)) (.fork (leaf 0xf61d439863) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x11620c05803)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1d239464869)) (.fork (leaf 0x13625c49883) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xd619431823) (leaf 0x11f88e)) (leaf 0x19a324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 1 4 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ae33c648c7)) (.fork (leaf 0xe61ac31823) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x720dc19817) (leaf 0x1d638c5586b)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1be35c4b857)) (.fork (leaf 0x1e61cc31833) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xe214427811) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1d22e454889) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1d61bc3686b) (leaf 0x128820))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1be2844f81f) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3c43c8730e41c630851062)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13683c))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0x1a233c668cb)) (.fork (leaf 0x1822e45a839) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1da3446684d)) (.fork (leaf 0xee1bc33863) (leaf 0x12581a))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1ee3d479873)) (.fork (leaf 0x17627c4d893) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x10e1dd)) (.fork (leaf 0xfe1dc33857) (leaf 0x133836))) (.fork (.fork (leaf 0xee15c23817) (leaf 0xba16c2684b)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1ba35469855)) (.fork (leaf 0xe21bc3582f) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x20238460881)) (.fork (leaf 0x1c629451883) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x10f18d) (leaf 0x125643274))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xbc5712e0)) (leaf 0x17e2ec5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 113 [114, 115, 121, 97, 81, 49] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(prev h 3 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1d633c668cb)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1da3ac6686d)) (.fork (leaf 0x114197) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1ea1d432855) (leaf 0x105e04406))) (.fork (.fork (leaf 0xea1742a815) (leaf 0xda19416825)) (.fork (leaf 0x1da2f45682d) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1e2344668c9)) (.fork (leaf 0xe21b435865) (leaf 0xeadce252))) (.fork (.fork (leaf 0xa212423809) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1c22844f89d) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x13623445883) (leaf 0x1388c0))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xb355f2bc)) (leaf 0x1822f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1a233c6388f)) (.fork (leaf 0xe21a433865) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x17a2744681d) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ce394718c3)) (.fork (leaf 0xfa1ec3585b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x17a2d44e895)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1be3646b8d3)) (.fork (leaf 0x1021c437831) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x2402803004003004)) (.fork (leaf 0x10f1a5) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1e23a472869)) (.fork (leaf 0x1a224446889) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xce19431843) (leaf 0xc3d802fe)) (leaf 0x1a632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 0 7 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 5 5 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1d232463889)) (.fork (leaf 0xea1a432845) (leaf 0xcf597242))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x16e27c4b893) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1b235c6a859)) (.fork (leaf 0xf21d439855) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xee15c1b817)) (.fork (leaf 0x1d62ec5588b) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1e2344678c9)) (.fork (leaf 0x1d61bc3582b) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1ca38c62865)) (.fork (leaf 0x18628c41803) (leaf 0x13783e))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x1ea3cc728e3)) (leaf 0x3e85f0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1ce19c23827) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x13a26c4a88d) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1021e43b859) (leaf 0x10de14426))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xee1cc33863)) (.fork (leaf 0x1ee2e45b837) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1ea35462855)) (.fork (leaf 0xfe1bc3384f) (leaf 0x12d82a))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x5b036)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1f23a4738e5)) (.fork (leaf 0x11218f) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xc05792f0)) (leaf 0x2023045f8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(prev h 4 5 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x19a32c4684d)) (.fork (leaf 0xde1a433847) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1b22e44c889) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1c23746689d)) (.fork (leaf 0xf21dc33837) (leaf 0x10960b264))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xee1cc1b833)) (.fork (leaf 0x1722d452895) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1e635c698c3)) (.fork (leaf 0xe21b42682d) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xd216424809) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1422744c821) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ee3a473867)) (.fork (leaf 0x19a2744688b) (leaf 0x12163b272))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x11b806)) (leaf 0x1822f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x19e32c4784f)) (.fork (leaf 0xf21a433849) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1f23d4728b5)) (.fork (leaf 0x14227c4d88f) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1d639c718c3)) (.fork (leaf 0x1021f43d85d) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1822e45b8a9) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1be35c69897)) (.fork (leaf 0x1e61d439863) (leaf 0x12f82e))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x12222408809)) (.fork (leaf 0x1101a7) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1da3ac718ab)) (.fork (leaf 0x13a2644a893) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xc758730c)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 6 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ca354668c5)) (.fork (leaf 0xe619c31843) (leaf 0x120810))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1de3ac718ab)) (.fork (leaf 0x16a2744a893) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x1ae34c63857)) (.fork (leaf 0x1e61ec3b873) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x19222424809)) (.fork (leaf 0x1622a453889) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1d21a433849) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x17e2844f897) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e639c718c3)) (.fork (leaf 0x1021f43a85d) (leaf 0x114621440))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1ba354668c5)) (.fork (leaf 0x1722dc54839) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1a23346288d)) (.fork (leaf 0xee1a433827) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x2023c4778ed)) (.fork (leaf 0x13e2744d88b) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ba3546685d)) (.fork (leaf 0xfe1dc39857) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xda19426845)) (.fork (leaf 0x1ea2d452895) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1141d3)) (.fork (leaf 0xfa1b42682d) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x14227448821) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1ee39c718c7)) (.fork (leaf 0x19a2b44888d) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xb8d6a236)) (leaf 0x17a2d45683d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(bitC h 40 1 3 (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 2 4 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1d232462889)) (.fork (leaf 0xd219422825) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1c23646b859)) (.fork (leaf 0xea1cc32855) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1da2b45582d) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1c234467851)) (.fork (leaf 0x1d61ac3182b) (leaf 0x129822))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1da39452865)) (.fork (leaf 0x19224444809) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xb0d5a2b2)) (leaf 0x3e85f0bc1762c85503a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x12681c))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x13a26c4681d) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x2023846f8a1)) (.fork (leaf 0x1021e43a839) (leaf 0x134838))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x2023f44087d)) (.fork (leaf 0x1ee2dc4b837) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1de1bc3382f) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x6d05a)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1d239c72869)) (.fork (leaf 0x12223c46889) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1021842c821) (leaf 0x11e80c)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 0 2 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 91 [75, 123, 27] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1ca1d432863) (leaf 0x121892))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1aa2d44a815) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xba1540e815)) (.fork (leaf 0x1d62b4558a3) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1c2344678cd)) (.fork (leaf 0x1d61b43584b) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x13e26c4781f) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1d239471865)) (.fork (leaf 0x12622c41803) (leaf 0x11762726c))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0x1b235c6a8d3)) (leaf 0x1f22e45a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1da3346284d)) (.fork (leaf 0xee19c31827) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1ea3cc69873)) (.fork (leaf 0x10f19b) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1c237c6789f)) (.fork (leaf 0xee19c2b837) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1a233c2884f)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ea35469855)) (.fork (leaf 0xfe1bc35867) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x7)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1ee39c638a7)) (.fork (leaf 0x19e27c4888f) (leaf 0x126645274))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0xbdd742e6)) (leaf 0x1fe2fc5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(bitC h 12 1 1 (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(prev h 3 7 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1d6334658c3)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1722644b889) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1b235464859)) (.fork (leaf 0x105175) (leaf 0x107607262))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xde19c17827)) (.fork (leaf 0x360300588ae1582a048030) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ae354698c3)) (.fork (leaf 0xda1ac3284d) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xa212422809) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1c22844f899) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x19626c45883) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xb4d62234)) (leaf 0x1fa2f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1de3446788f)) (.fork (leaf 0xd219c32829) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1d6394718c3)) (.fork (leaf 0xfe1ec3585b) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1822e45b8b5) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1be3646b897)) (.fork (leaf 0x1e61dc3a873) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1f23a472869)) (.fork (leaf 0x1a625449883) (leaf 0x13d84a))) (.fork (.fork (leaf 0xd619431843) (leaf 0x11f80e)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(bitC h 57 0 2 (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 88 [87, 86, 84, 96, 72, 24] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 1 3 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ce324638c3)) (.fork (leaf 0xe61ac31843) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x7e0e41b833) (leaf 0x1d638c6586b)) (.fork (leaf 0x1aa2744c895) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1ee37c6b857)) (.fork (leaf 0x1e61ec39833) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xc214427811) (leaf 0xda1341680d)) (.fork (leaf 0x1d22a452889) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1d21a432829) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1ea3545a875)) (.fork (leaf 0x1be2fc5089f) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1e63ac71863)) (.fork (leaf 0x1021fc3783f) (leaf 0x115623444))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0x1de39c678c7)) (.fork (leaf 0x1822e45a899) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1da3446688d)) (.fork (leaf 0x1ce1a433827) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1762744d81b) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x3b83f0700dd1b43504e05c)) (.fork (leaf 0xee1cc2b837) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xee19c2b847)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1ba35469895)) (.fork (leaf 0xe21bc35867) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x2023c470881)) (.fork (leaf 0x15629451883) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1ce38c53867)) (.fork (leaf 0x10e18d) (leaf 0x124e42274))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xbbd702de)) (leaf 0x1822fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 31] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(low h 110 [109, 112, 106, 126, 78, 46] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(prev h 3 3 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x19e334658c3)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xd259d338))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1da3ac668ad)) (.fork (leaf 0x111197) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1b235c4c859)) (.fork (leaf 0xfa1d432855) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x14227c1081f)) (.fork (leaf 0x1da2b45282d) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1c2344668c9)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x112a23)) (.fork (leaf 0x1822844f89d) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x11e23445883) (leaf 0x138840))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xb2d5e2ba)) (leaf 0x1822f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1de344678c7)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1ba2744a81d) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1e639c728e3)) (.fork (leaf 0xfa1ec3985b) (leaf 0x110619430))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x1be33c4f88f)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1021c437851) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x610a212422843084)) (.fork (leaf 0x10e1a5) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1e23a4728a9)) (.fork (leaf 0x14224446889) (leaf 0x12c651278))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xc357f2fc)) (leaf 0x1c631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 0 6 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 5 4 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1b232463889)) (.fork (leaf 0x1ca1b434865) (leaf 0xced96242))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1b235c6a899)) (.fork (leaf 0xf21d439865) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x13e25c0f817)) (.fork (leaf 0x1d62ec558a3) (leaf 0x1686c9590))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1c2344678c9)) (.fork (leaf 0x1d61bc3584b) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1be2fc4f897) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1ca38c628a5)) (.fork (leaf 0x18624c41803) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1da3ac728e3)) (leaf 0x17e2ec5589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1ce1dc33827) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1e638c69873)) (.fork (leaf 0x1422744d81d) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x106a0b) (leaf 0x10de14266))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xea1cc32863)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1ba3544a855)) (.fork (leaf 0xde1ac2782f) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x5a034)) (.fork (leaf 0x16a2b4528a3) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1e23a4738e5)) (.fork (leaf 0x11018f) (leaf 0x128649276))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xbfd782ee)) (leaf 0x2023045f8b9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(prev h 4 4 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1d633c6584b)) (.fork (leaf 0xee1bc34867) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1722844c889) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1c23746a89d)) (.fork (leaf 0xf21dc33857) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1622b41882d)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1e635469893)) (.fork (leaf 0xe21b43282d) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xd214424809) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1c22844e899) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1de3a473867)) (.fork (leaf 0x15a2744688b) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xb6d66234)) (leaf 0x1fa2f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1de33c6584f)) (.fork (leaf 0x1d21c434867) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1021f43d86d) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1722dc5a839) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1ee3646b897)) (.fork (leaf 0xea1cc31833) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x18620c21803)) (.fork (leaf 0x10d1a7) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1de3b47586b)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13065927a))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xc758723e)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 1 7 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 6 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ca33462845)) (.fork (leaf 0x1c61cc33863) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1ae34c4b857)) (.fork (leaf 0xf61cc31833) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xe214427849) (leaf 0xba1340e80d)) (.fork (leaf 0x1d22a453889) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xf21a432849) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x17e2844f88f) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1e63ac718c3)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x114e22442))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1722dc4c839) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1da374688cd)) (.fork (leaf 0xd219c23827) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x104139) (leaf 0x2023c4768d1)) (.fork (leaf 0x1762744d893) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1fa3746689d)) (.fork (leaf 0xee1cc33837) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0xbe15c27847)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1b235469895)) (.fork (leaf 0x10616d) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x2023fc60881)) (.fork (leaf 0x1c22844e821) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1ce38c638a7)) (.fork (leaf 0x19a2744680d) (leaf 0x13a844))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xb9d6c236)) (leaf 0x17a2d44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 2 6 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1d234464889)) (.fork (leaf 0xea19422825) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1da3ac728ad)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1f23646b899)) (.fork (leaf 0x1ea1d439855) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1da2f4568a5) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1e234467851)) (.fork (leaf 0x1d61ec3582b) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x14227c4e899) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x19226444809) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xb1d5c2b6)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1422744681d) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1021e42c839) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x1ba3344e88d)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1021c43786d) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x79072)) (.fork (leaf 0x1ca2d452825) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1d239c64869)) (.fork (leaf 0x16224447889) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xc2d7e23c)) (leaf 0x1c631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 0 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 5 3 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ce35c678c7)) (.fork (leaf 0xea1b434865) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1ae2644b893) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1d62ec568ab) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1a233c66891)) (.fork (leaf 0x1d61bc35863) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x17e27c4b88f) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ea394718c5)) (.fork (leaf 0x18622c41803) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x1ee3cc6b8d3)) (leaf 0x1f22e45a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1da3746684d)) (.fork (leaf 0x1ce1dc37867) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1422744d88d) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1be35c6789f)) (.fork (leaf 0x1ee1dc33837) (leaf 0x10d613266))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x20238440861)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1ba3646a895)) (.fork (leaf 0xde1ac3382f) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x10914b) (leaf 0x4e01c)) (.fork (leaf 0x16a2a4528a3) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ce31c53867)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x13b846))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x11d88a)) (leaf 0x1141bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(bitC h 36 0 4 (by decide)),(filled h 13 (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 4 1 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1d633c658c3)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1722644a889) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1b23544c859)) (.fork (leaf 0xf21dc39857) (leaf 0x132834))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x620bc1682b)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1ae35469893)) (.fork (leaf 0xfa1b43582d) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xd212422809) (leaf 0x110a1f)) (.fork (leaf 0x14227c48821) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x13a2444688b) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xb5d64234)) (leaf 0x17a2ec5689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x19e32c6388f)) (.fork (leaf 0xe21a433849) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1e6394718c3)) (.fork (leaf 0x104a07) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1722dc5a899) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xf61d439833) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x12620c09803)) (.fork (leaf 0x34c3985b0ae15029c43026) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1d239454869)) (.fork (leaf 0x1a625c49883) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xe619431843) (leaf 0xc658523e)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 1 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 83 [84, 87, 91, 67, 115, 19] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 6 3 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ce33c648c7)) (.fork (leaf 0xea1b432863) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1d632c5586b)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1ee35c63857)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1d61b435863) (leaf 0x1288a0))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1f23dc798d7)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1131e3)) (.fork (leaf 0x2022043c841) (leaf 0x1368bc))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0x1da3ac668cb)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1a23344684d)) (.fork (leaf 0xde19c31847) (leaf 0x12589a))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x17627c4d88b) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1c237c6b8cf)) (.fork (leaf 0xfe1dc33837) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xbe16c2784b)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1aa34c62895)) (.fork (leaf 0xe21bc3382f) (leaf 0x12c828))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x5)) (.fork (leaf 0x1c629c51883) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1ee3bc73867)) (.fork (leaf 0x13e2444788b) (leaf 0x125643484))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xbcd722e2)) (leaf 0x1fe2fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(bitC h 48 1 3 (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(prev h 3 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x19e3346588b)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x123816))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x13225c4a889) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1c23646a899)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x106605262))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x15a29416825)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1c234466891)) (.fork (leaf 0xe21b43582d) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2023e4748d9)) (.fork (leaf 0x14227c4e821) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x13623c45883) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x11a804)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1de37c688cf)) (.fork (leaf 0xf21a433865) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ce394718a3)) (.fork (leaf 0xfe1ec3986b) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x1ba3544e895)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1b235c69857)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x640a813024043084)) (.fork (leaf 0x16e2a4538a3) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1a228448889) (leaf 0x12d653278))) (.fork (.fork (leaf 0xce19431823) (leaf 0xc4581300)) (leaf 0x1c632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(prev h 5 6 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1a232462889)) (.fork (leaf 0xea1a432825) (leaf 0x122814))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1c23646b8c9)) (.fork (leaf 0xfa1d439865) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x4207c0e81b)) (.fork (leaf 0x1d62ec5582b) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1a233c64851)) (.fork (leaf 0x1d61ec35863) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1be27c4b81f) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1ca38c52865)) (.fork (leaf 0x13224444809) (leaf 0x1378be))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x1de3ac738e3)) (leaf 0x3e85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1ba2744d895) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x116a2b)) (.fork (leaf 0x1021e43a869) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x2023c440871)) (.fork (leaf 0x17e2dc53837) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xfe1bc3382f) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xda13425845) (leaf 0x5d03a)) (.fork (leaf 0x16a29451825) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1d239c728c9)) (.fork (leaf 0x11318f) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1021842e859) (leaf 0xc0d7a2f2)) (leaf 0x2023045e8b9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 82 [81, 90, 18] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(prev h 4 6 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1ba344668c5)) (.fork (leaf 0xde1a433827) (leaf 0x124818))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xf21dc2b837) (leaf 0x10960b414))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x1722dc1c837)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x1e635c69893)) (.fork (leaf 0xfa1b43282d) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x2023fc778bf)) (.fork (leaf 0x1822844e891) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x1d239c63867)) (.fork (leaf 0x19a2b44688b) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xb7d68236)) (leaf 0x17a2d45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1de33c6388f)) (.fork (leaf 0xf21a433829) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x14227c4d81f) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1d639c718a3)) (.fork (leaf 0x1021f43d83d) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1822e45b899) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1be35c69857)) (.fork (leaf 0x1e61d439833) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1322240c809)) (.fork (leaf 0x1131a7) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1da3ac7186b)) (.fork (leaf 0x16a2644a893) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xc7d8830e)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 2 2 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 79 [80, 77, 15] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 6 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2bca1dfc5230a2d0a4e1498ae4877b1dd43b743b9952a1f4456143b58a46144a1d7c39715c50e7e19a8b45066d0e6678284751e0d0e4e7a7852d1ea10e46436887710bd0e3e42e8b8d10b50e367af82171ec10e0e45f838287132a64579438792f6286a1c2ca150e2e2b7a1c1c8bd03d9077e0ef8ad88703224c44a8af286ff2a3c54b8af286fb10c45a284328473358c11c8d6486f722145c6888286972b7c38b87a283a7074c570434988ca2d2c2334345905a28521a0c2170ad10cfe2898ae6867b07c4184880d111501f603e861315c10296572842d086a029423881ee86772b640b884d703a901e603b807914ee2b82197cadd153e1d92195c1f90db61b4a194c17108bd0c7e5738a7714bd0c761b3836303dd07660ec8ad886371e241844315910e2e2c445430f930626140f64309912e22440f84307907628ec44143058b86225c430430387d61462180c5470a1d0bf648b82fc83a7074c47282fd923607c203cc0790e8d0bee56e85470116089a17ac5470a921daa177c61315ae03bc176c11f024207ba175cadd0a96023c11342e9916622dc0f641d395c223840e988e485cf2b5c1db82e580ee039a171c301060607ba16fcf811f2109d613a8dc485b709d46e142d984ea370216bc2751b7d0b5613a8dbc8437086c66d42c18436336215ec21b19ad0aee10d8cd48573086c6694247848e333215bc24719950ad61238cc88567091c66342b1848e3312130c261195d0abe1308cac855b098465542ab84c232a214dc261194d09ce1398c48852b09cc623429184e63112144c2731885098e1318c2684d309a460b428784d23052135c26b1811097e1358c06848b2fe4122825f17d50a061228be684ff2b542eb427b95a2172213bcae3072909d66dc80011b7509b61d9839a83ab075456c40278222009c08b426780ee01c2132c987131207b2130cca303f23292123ccc1198605ce0b98ad8846f32c45978cb28437333c0fe8cd080173134005827104e6322410d8c391892316c0058c8b18e2319210dcc79185e2c6c618400b84ea09dc1398c4b04e230f41368c2d04d230741338237048e0984132821b00163e3c7c68bac8017002c5dd421b84362f22132c26517a509861308be0848f091c5f84237846e3002133c267181d09de62f8c4c84eb31d46324245848a2f540f98bd6848b09145ec4273987e07ec620427184c609b4615426384e209cc131825f048a2fec5fe8bf517d22fac5f28bd9029a2f5a139c26b181509c61348c1884db09b41358267181909b61348c1a84d7300c0018c0484d330440fb8c1284cf08dc1318bfe846f091c11b8bee848f09841238bde84c309941308bd084cb09941338f8d1f162eaa133c00b1771099610d8bc684c708dc12f8bec846f091c11b8bdc848f09841238bce84c309841318f8b1f122ea2131c00b176d098610d8bc484bf08dc1228bda846f091c11b8bcc848f091c12f8f891f0e2e9a12fc00b1769091e10d8bc2848b08dc5e58245048e3e147c18ba2848f002c5d8424584362efa11bc237048a3e1c7c28ba4848b002c5d942379782086e5698bbc80172b3c5d7400980122d94005421980122d8c005421780122d84005420580122d7c005420180122d5c005400780122d040054005800a2c0c00341fd800a2c0400341fb800a2bfc0034003800a2bf4003400180022bec00141f980022be400141f780022bdc00141f380022bd400141f195aa2b4457741ef95a62b3c57641ed95a22b5457541e1959e2b4c57441d39042001a0e0c81b000d06ae40c800683531fc400141a78fda000a0d2c7eb0005068e384800683331c1400341858e02001a0c1c6d100050606367800282ff1b34001417d8c62001a0bdc5f9000505e62fb800282ef17d400141758be6000a0b1c5e9000d05862f2800682b7178c00341558b62000a0a8c5af0005053e2d68002829b16ac001414b800e16a40024149800e169c0024147800e168c0024145800e16840024137800e167c002413580061674000412d8006166c000412b80061664000410f8006165c000410d8006165400041078006164c00041058b160022081c589001104062c1800881ff160400440fd8afe002207dc57d001103e62bd800881ef15e400440f58ace0022079c565001103c62b1800881cb158400440e38abe0022070c4ed0011037e275800881b713a400440d789ce002206ac3e3001103461f08008819b0f7c00440c5857a0012061c2b70009030615a8004817f0acc00240bd8562001205dc2af000902e61558004816f09dc00040b584ea0002059c26b001102c61318008815b098400440ab830a0012054c1830009029e0c08004814b05fc00240a382f60012050c1790009027e0a88000813b0534000409b828e000204cc0a70009025e0528004812b028c002406f81420012036c09f000901ae04e800480d3026c002406581320012031c0970009018604a800480bf01b4000405d80d6000202dc06900010166031800480af0184002405580be0012029c05d0009012e02d800480570164002402980ae0012013c055000900960298004804700ac00040218052000200fc027000100760028023000d006e0028021000d0066002801f000d005e002801d000d0056002801b000d004e0028019000d004600080150005003e000801300050036000800f0005) (q (ReplayFast.packedGroup 6 0xb5e16b82d909a2378a16cc4ed1be10b5e2758dfe857b0af416b84d11bc10b5e2768dee857b13ac6fe42bb85760af42688dde857b13b46f642bb89d637ea15ac2b5057613446ee42bb89da37aa15ac4eb1bf109d613a82b50a7a36a215ac4f11b6d0ace16d82b30a7a369a159c4f11b690aae16c82ab0a7a3692155c4f11b650a2616b82890a7a368a144c4f11b610a1e14382bd04d632e415a428789ce3392140c28105760acc1558cb68503139c671425f85121324274828704be0a0427a44898ee61ddc3bc8775094a203c0f885d3110e122425344519cee39e42288530872b2b8c1ca45b594560d12293c5450a4d054e0fc83ef02b2054a038c1f7011601c21dac3b515cd16ce0fb808f00e110565728473082916c6100892f12cd099e0fb826687732a6c54f8aa106522b72004c00907710e162ba83848b5f0d645a5835a8b5b01bc03083568b572b6c3a78b710e99061e0fe847302ce078c0ae8186879f0f3c08c437d86fa2b92287c50f15cd145e28b8ae68b531db456e45a78ed22b722d2c74b15b5168e3a48ada8b431d3c56d459f8ed62b72198c33115c1167600087f2842f085c5594587800a20a210cc2190b0d03ae0758ad68b370e74571459987362b8a2cbc7a115bd16563cf8ade8b2707ec31f459191ce2b822c7c8e315c109e600082788b1b024c56a86248b17239457045898402259a216c42d15c916160fc815286670ccc5704335866a2b8219cc33915c10cde19b8ae089df07dc03840ef81de2b5a073c0e715ad03a60748ad681db03b456b402d83e600b20edc1db15b10afe00282be886b10d4572442b88562b92218c43115c910be2178ae4886710cc5724205840a13ba0ebc1d715b1019e001806684df07e4369422b84562b72116c22d15b908a61148adc800f001c137422f845e2b722c1ca6515cd16060048ac28aff2974573457d8f462b7a2bdc74715b515e65318ae68aef297c57345118a222b9a27dc1f70bf511f63ce8ade88ef00242c642ad88ee11f4578426b855a09ac64b8c8f191a049c56b426b89f63194634826b189915be5738a9d089915a62a9817104c1159e56c819502d607522b2cad902ca078c0ef456384aa012408843f587ea07822b0ca19171e284227ac4f517ed0e4e1c98f548abf0e4c7a944fb89f6320a274c4e9184513262648c328abb2b740488255044d156656d860d0ab1156e5088a1507c6212c2da455995b61ddc3a545579ac61dec6b2454d9cee247473c4549800a07ba29ecd9f04ba367229ccd711ae6358c6b28d57167e353a299ce29113238aa298c93115e514be3b28adc8a4f0a9c234452582e2119a290c3ef15c9130e18484c303e107760ee8ad88a3b29c45358af28a2b2b9453b8a7b15c20a3c216439587362d341ca451392322454579430186022b9a283cae5051611c421845058c262b5c0778b0701d51406572828f0a4610b227ec553044d0cbe56e8623065d136e26d818d095510de389871903d90a4655a85ca84bb097456c4271806206ca131c71b0e3a07b2130c4e1086d091e0f985b4846f0d4473140b7813e02dc0f0421b86ca0d84578400b846e13f410d824704d232fc130800b189a098c62b8290801731941388c71190e002c65044fd89ce33a211bccfb19f213f411b8cea89fb09a465d82b705820abe2738ce684d30abc27e84fb190e09a41388c7289fb327427d8c8118f2326c6478b2b191913ee134829198da3192135c24518a509a6122826318b1091614884fb09fa09a413584f5048913f62748c2489f7132461a44f597e601445fa44f19b56001c6d644ed9bca00146f344eb9be620c46fa444b9e4a28b4793439395ca0e4c7a8844b1e9d0e4e1c98ae6852b3dc410c8f7284e73de40048f7a84e3098c62e8273099209c461c4263852a13ac274826289d7132461b44e9983e2b6c610807d15ad139e66e8adf0e3e337a268cdd90552375a113c22715b9133656c81e700860762264cc2f012630c2263ce231c6e38e4262ce291c5638745a98e1489871ff443244bd927e24e457944b78896293428b44af8eee1dd4184428380020b1414144a7914a2bca252c883111a174c24481f1113a2bca244c89b09110a0e1418278894328645c88a1289171d3456d4489914207c2241c4251105120656d8a770e9111ee56d8199030a1d2222bc3170f160e0218bc78f0f260c22188c317062207ba229cd631aca1e5c56d44519cee39e41ea893515c111365738a5d172a2992118c23115b9112e2928ae488931454573444395ce2a6c4bd8a5c88730d4c05d8358886f0a9c22f403785da00dc07444298f6a2b5c01d80e8884b20dc41c81ec80a3014456c442188e211cc0f7441d91c22b8220dc933126e07c206fc0030406037c033441582ba0df2209cae508e60574218440b95ca11cc0ae843288130a7c238840188d22ccc23142439ac6090c6b243939e9e3d441c98a7915c10ffe56f87cd0f410f9e59881da87cb0e0c52e43e392fe25f40f643e19a2e34aa1efc6190ed50f764748ae087b70fac1df438995220e221eccad903be2ccc0ec43d79e72081479d43d59cee0da473c411b84aa046a1e9c1f10ffa23a21e8ca9115320e021e7cb1702290f367258e5e87973afc1008ec087873d6c1e143c98ede2b721e2c3f10a210e361c68f6487870e347b1439f873e2b821e0ca95151a) (ReplayFast.packedGroup 6 0xde473c472f83de191c392c0350d191c8e2c48af28e43118c5a484668e3f29445094719855e0b0238ac5550a8a15e2389cd391a811b5608c843905d910de21b86d48e1f261c37f470d9ac61e1c6b2441b9cee106c73c470b90821072384c4bb04091c1e2cf81990a5d1c1651e85808e0728ac5094701854a117a37fc7f70b391bf62718ad88df714ec23784628df30b3c16581e08def221c5c488888de7174c44346ed9de60e643148efd1e1e1b0a375cdc705263722374cea107763a8a373cdc7100a3722360c46f0d811b966b187911ac91b5636a826e865f2a7c311832f0332167a364c6130c7e185c74c862505b61b22371c09306a51b463b986d08dbf2da443146a995ba1dd435446dd80fa039a0a1c2ed023904f66478c8d027a050c0f746d9854a10020fac1f504091b4e2678af08da31de457946cf80e613ba366ce851d310136026866a81b7036c57846cb861207c4406888c8d9318a476c86c31dd63bf478746c7902e28ec44646c59e5e138c79846c38bca178c1c685e7055e0f0c16046c188da2bc235fc77703e11af62e18a2b0d77217c5c188608d73181c27d46af8eee167a0c2c1850b55186e23684cf08cd16e63bb861b0b3d0f4e2dc824683a72b840e982fd0c1a0f4a356c4b509b519de56e855302e21572296ca8b0a5a2b822b4c3150ad108b633b8adc845708ac598822c8d57082410386408d531bcc2d446a78552243c1a946a5946e1a8e5108a1a8d1b06d459681ba8d172b84146836306711a260c881e08d0b1c5438881ec8d070fbc1f681e0880f262c2038ae68ad305c42a985691116221c15484e308bd19ee044822a877b2b7437983bc8cf307c4184880f111919de30c87770ceb0f245bf859e8ce70fa457243f584ba165a118cadd045e2c7411843e795b20f9c0ec43f387e60fd2127c24f04ae2bc2338cae10cb2191c03d839e8cdf00d4210466d8126187c1ab466b8062062c0164669854a09e21edc3db15cd199e0ae81b88ccb1ed4173466395ce152c28786618412081c0f0465f850a09e232ec25d08f9196e3e587a90b2d19660f181e70639195e0c7847c8cab09342cb464b82d61612201c40508060782324c1b1166e06ca323c1e303ce07ba322c71714561282296c52d15c900e601c81e7036d190e32684fa87770eec4a18ae08c830b4416981e08c7f3a1474383d51cd6393472b463d8e5a1c8c2be463b88de14ec234463995ae03bc58980e88c6f01ec07544a79e12129a31acee31df518ce7718ef485b33b4c75382d88c6339f474844d189a239b22efce531cd917767298e668bb738bc7214289851238622ebce051c3113c67028e1e89d713c427545cd9ad235f22e5cd691b0517262748d528b8f34f46a945c59a7a3562273c4e71a550a6e14d8d088b8333bc68445bf8536340a2deccef1a0516ee2dd85dd1ded16ee2de85bb0b9a3b522dec5d71dc916ee2dd82d90b963aa22ddc53d0b923a4a29ec4ed0b8e39fa276c4d10b8a39a2268c4d10b823952268c2d50b7e391216ac2b50a7a38c215ac28909da386a144c4d105120ad416a8dce89a3134470342898b6e0a242de8d948b6f14c42dd8d7e8a6313d42db8d6a89eb13a42988d5489d313a427a8d3e89d3139c2748d2c89cf0ae42738d1885730a6c15c8d0485370ac414d8cf0806f005c00a8ad7006d112e520898e87af29042ef42df956e176a140cab5129909161228c7d0502112c64a42b1848a0ac416f8c7e87270f5c1c945e987ae17a22f2c5e50bd118be7818f148c573c0c78946299e023c4a313cedb1de1189676d8eee8c2f3a7425246139cea3a2a308ce731d15183e73a8e888c1739cc74446099c963982302ce251c75180e7138e3a8c03389471e45fd9c4e38f22fdc2d71c2109d66c482748bf3362c13a45f79ac235d22facd5f1ae917ce6b08d768be334cc6a445ef9a6a352a005c00b1a4917b60058d22848b17b41228c548bdb314463542739ed209ca160cf6704e50ade7b48f6c855f3d9c7b6426984d23432143c2691a15002e134800b1a1d09ae1438cf284d317b415782c1056e09ac1348cbc8bdb0a1c67b45eb850e33d2139cf6b04e50e367ae838c87273d341c945e99e960e4a2afcf490abd179e7a3855e87af3c8c1eb45e59e420f5a264cf1f0991178e78e84c8894f3c6c25345e19e32129a2eecee10baf173476844a59d5e129216dcead05b50f2e75583cb1d623ae21e5c3cb1d8d17362e585cd1d4a3ac475a45cd87963b0a2e5ce8f0b9339ec2e3ce650b8b39442e0ce410b7f38b429ece1709db134470142d79baa0b5a15ecdd305790aee6e882ba89d7373415a44d185aa13ac2768dcb09a2376a276c4ed1bd113ae2758df684eb366c13a42b39b320aca155cd97055513c66c9828885ab16f416a84f11b2214f46d044f189e236ba2decd7b0b77359c2dbcd510a6334ec27acd2909d33454273cd0105730a6c67642b199260a0214dc44b09ce0ae41588cb519220a6a273c4e719c1112e63d82df98a2319a12fcbe504bd0a565f1825e84e70b7c13982951eed09ce1398f7e85bf0b7c22582951ee9112e1398f7c87af0f5c79b844b1e590f5e1eb8f408993132479a844b1e5513261eb8f3e894f129c799844b1e51129e1eb8f3c894b12947588ebc894b0f2c76542db85b63ac475d42db87963b2216cc2d91d623ada16cc3cb1d89))) (q (q (ReplayFast.packedGroup 6 0x193c13246178baa1bda2a7c6170a9d1296252854e8577129431242ab85560aea143c2871a3d09a61348d208a9f153c31342db8a9e3bb216bc2db1cfa3a5a15ec2bd0dce0b5c70947d5857a383a1e5c2bd1c190b6e1e587d485473a6c16d424d849a2b5a008c0110545227609a89870dd11da6165876890e322d443848218a5a20822c7c82b0b1d1ee60ca87b8865f0cbc56e470f90661c3a353c5550d4d196e32d8ade9137181c32143bf92f62b9c4c083bf15c9197e1f682a50cbd14962a385248ea30124335458b8b162b82388c9550ea10a0e1f682a50505185636d871104dd17fe30a85ff0c8517062f585c08c6f18dc56b4885810a045a43fca770af121f613c81e08d9b1b34775487b9d320b6a43ccae713120c7a151c403054521de57284bb08da10d2357cae7116a29dc3574875916a0994438ca77105121be1fb83f903c121b608b8b0d023121ae30b862490d33a04433c7d51d2a0f2a115c22b15b91e9e3e687a68d9b153c73786cd05b521967148b531c5518c631882d890bf1c6c4bf8a1090b720b43deca2d143514b62968ada8e8b1ef456b413b8d8204ec0a0842085632b746a685571aae35b2121cad718ca0ac211cc24304722bc2258c45f017a119a156c123024a0ab417644ad896212b229ccd730a7235346ab470d8e8a1c340f842039ac61efc6b241ff83fe080c578484f811a13ba410ca77104121167428f0f1d323bf416d88438a9e3baa41fc4d708bd20ee26b846690732b841468332905f00d43f74829953e299a413c2a906b90cce570833916260cca412c28d03dd20865708821051e2b92411c20115e5208657083b70671207e3e6852e903b02441ac481b926a085a022c045079d01f603e8ad6903329dc5334815953a299a405c00306e607ba403c16d08bd201653b857a900720542ce480195b2076c58681dc8fff28ac50e40ad815a086a3fdc057009606da3fcc59704ba077a3fac15915c91ed656b87b50fe700d407447f182be06da3f7c7af0f6a06d20afc15f15c91fb63f387eb804e10e40f747e98a6638ca2bfca9d0afd1f9e08f8087022d01ae073806b01d11f960488352814706cc05181b48fc7048c0928af08fc303140f747df811e099a1e2cae70a460f123c6cef30c5217941c68efd1e1e178c3c642b1824e0ac23eecad902ce078c0ed47db83fa07c23c3cae30e9f1e5c5a887aa8dd30a4c2f6859c8d8b2b94362874e8d931b1437487871c72392471986c884d71bac67f8ad919d607ac1358d071a351bb636286ec8d871b1436145bb8dd21e1c12f86e70dd616ea30bc6e90c2d0b663c386e905b1129e36284a68bc31b142f043cb8dd20f2a2f5c6eb0bd513ae37384ea85771b9c15d45318dd6097c2988d82857b1b9c15e45fb8dce17ea143c6eb050d1f66375826a8537097c375829a84d31bac13442b58dd61b9c12f82b48513097c37586e705111726375825f0b9113d6375825f09e913b612f86e70dd613b216ac25f0dd61b9c16a8e428b7f097c37585be8b6f1bac12f85b68faf097c37585311af9139e375825f09cd0ae6375825f05710ac6375825f05610916375825f048913a6375825f09d235622f8c00b0be117be00585ee89a31bac373825f09a1179636285e487271b141c945e98d8a17a2264c6c50991178e36285e28c4f1e1c31346258f0e189216dc6e905b512963748e9f09491f563c38ed68a9f1e1c76c4293900a0a4c57042598a9e134c12c857308ed1f4e56b8121006a03ba3e3c16f0b09125624a8a2d14291f160f082a506a5014e0d98053037108be0b8822e8f8714e43e0cd371a811efe3ca879103e11ef60768b0501d5163e40986fe8b17163c5c1858a8f7722e445d81ec8f73135c0b681d48f6f03040f7437595c20c741cf436d86da0dd4578407d80fa2b6a3d8c2c5059207823d6cae7153e15fa3d5cae30f4b0eac1cd47a395c20eac1cf473d95c2393c1ea873c8f432b742a9817104511e7e12f86eb19fe139a3cec17103b91e5e571839d87560e723c9c6c51dfe1d3431785e90bc61e3e1c6878d8bce0f0c3c2478b8bda1e261318a108bdb20ac41781ec872f2b8c16383ad072d002e37585ed001607ac67e400b850e002a3c3cecd080e3b3a375cae51962057c65946c58d8a2b6212fc25f15ad1b9e37386eb15c11ba63748ad68f0b3dbc139410588be118c08286c08f072b9c2a283da89c7138c26b8a148ccf078c33340cd819a0d623c0c7330d1607ba3bfca9d12f6299a3bec4e309ae286a3bcc29f06c60d723b9c7f510161672093cc8f024e32323b7c2a706b916e62dc8adc8d5f2b9c54f85788c332b7430c86ae8edb00bc020802c8ed7135c255470595321c123b4c2850545068e2bd81a30b490a8e15182788ecf00cc016476588420d22367c0830d9d1d8629b86b28ebf1dec1ef46b38a361462358c6b30d622bca3accae30eaf0b3413b40a988be119c14f80a903dd1b267238e5d1cde1b2236fc6df10c91d562a385188103020436744ad895a2bc23a8ca970e091d3e77f862f0d861d361cc8f0e8e973be4785474982ce11cc1a44747897e2bc23a2cd630f0635923a1c52906811cfe56d87770c1a0f7a39ece571cd63a021efcadb0b462dec2d2429595ba0c2425783de848b3194122425f852a00f412f4735941a15da399cae100f60d9c1cf41eb9a2207ac68947319cee) (ReplayFast.packedGroup 6 0xf2c6ab8d6d0c0638846c08e370556269c7048609145f3874364499f9a8635341588d57133d289e7318e5d143128967358868944736041554a1f86ba23f43f04a199cde184c31f886b10f618a44218efd1e1e285e2f185e885430a8413c40f38a6e03cc1ae45b78b6e13aa505c08d0221282655489fd85520d4a4fcc2fd0d9607c41848b890ffa161a375ce591cd622843758e8093ef146c29e88af13eb09240da49f3810e21b24f8c8b103da175412349ef92f61ffa4f6c97d0b1d26c62d285a3049a26c23ffc7170ffd27ae12981148de31b5c37889468637081c3254317862e0c6a4f4ca770efd279e048811093cb1ebc56d49e381a6033c0da49e183da187e30f889a93bf0ec457849dd92f62a6c40c49db8bae176a4ecc7f71005245e48b8114835707040d583dc93a3227c46c49cd884a268a1e2c3c515cd26f66b189731ac9097e12f84ed1cc6153431849b9875a0e823ffc82d0ffd0b5621a84310a5a0b524dbcd790b99189e31488430c4d12764358628892f25cc0f7448d892e123424d849d09321dac56c495b8e6207bc405ce7706e639e22c0c95b0b01189e77e8ee71e1e3be431385e8883739dc73c87311016106a4d2c953110d00be4d281f0805b00bc01642898512176a4d9ce7706de39e24d8c15f037126be3ba85a292f31aa414a48d991122dac4464785913e07c229acae70a3614d428b46eb87aa3932373c5e7078514f628d851f15e10b664bc878484bf38fc6268d2711b20b64373825f0dd614f474842759c7e25e413a478d92f21e32362c9790d891e4e4bc87928d9338fc4bc86c88f3f349c626879e8ddb25e437646c392f21b0a2ddcd27189a38fc46c85ba8bb738fc2ed4531989a349c29846099c7e18221e6ce3f07990a6e626829a8513313469382888b93313469385c889eb313469384f489db38fc6938c4d11b213b22dfcc4d0b7d16de6268d270b6d1f5e6268d270fad139e6268d2709cd0ae662682b8848b313412243e19a4e0f82274cd27189a13a22f8cd270be1002e693800b1a66352a268ce3f1a4e313446c84d0871b25e41c643c392f20f0a4d6ce3f1c8d26ae6938d309353349c69749a79c7e39224d2c80f0cf22dac44449a392ae175444149a195ce146c29b8516921b148c22bc4350876145a18dc45706360e02016c03f005914465738517167a144235fc7750d7d23a60ac85848f1f16942d5852d11d100ce019890c85ab057c2bd40db8862036c071c42d01c610c215acd271c7e313415a85db13020b522f4c9790bd21e3a4cfcd6f1a72171a012c02505fd26761b581ee9337154c47149999a4e31342df81eb07c1173e2e783d2932f171c4cac5cb055515be4bd856e932728b4509499182b2263e26081b2931705640d94985818a02ac0f7498190ca38524bccf570aaa3d622f7cd271a6217ba4bbcd5d0a7125d6573897b0b0525ce3bd824115b925c6418827692df063c56c464b82b2192a4b6cadd1a9e356c3e1496b95ce152c224cae70892143a02bc05703dd25a65718689875a166a0c9c1930d11259e2e684ea92cb2b9414785230869258e2ee863086b70d6c58e835c8cf7152c33d49619ac608f46b2495f95ae01ec1db874492b32b8c2cd8b510b3125566268c79024e0ae24a8c54b0ab9090e1218c4c91e3350c6ab88f0929f0f2c71043c58a460fc41e28b3d0a2d20d6419883503d925360f08949811e0d4a224cb5b0891201e20182a7100d251e38d826e8fb70dcc49987da928b00f401d8862926b2b5c0908900904b209418e893503dd2506153893d8aa61f9249dc367010e16ba49ac421057d24b671483111c5524ae1558d6d1b01029e05381ee813b0274113492790ce3b9a492c4151241140657283eb0a01248618e877906b2021c0f7491f95ca0574239842a914f056421642b3866201bc19c416f82de054a155c8d9055509d646c85f31aba09d46b885fb1b0a181415983cd0796182c710886b1c6e18a472488a70d8513ae46c84ea923b236415945f991b217e248dc8d904e90ad646c82b48513236414442d591b20b5248ccae50a460fac21a491780a2222248acae503c2056448a47db8fb607ba48acae50d0610841be491380fa13ea14bc29704f124464bd8a3b14352436024802c92130a9c29380a108bd240656b80350c7123f61ae806906a523ee2a285550b051e1672b8e710c2621ac31485e5071a1e141e185e70bc63c3c77e884310f63a1431f854d1cc51c4e6b885390aae1c4a2e1c04f0229130e18484c30b861aea47cca2d080e10b23dfc7bf15b523ce3728ada915338a44548e2a91e335bc477cd370b8d23b62208ef291d3057c21644d5814211a2235c4d508d5239e126857a91cb024c2d348e382e220fa470c24d0af9237e37a826e91bb1bf42468a1891b714b4291858291b3363c1268d8c84d309a435bccff1a0d1ad635a86b703e113ce29684f30b05235e18e835a91ab20442ea81ec866f0e841d883a515e102ee05c80bb066d232606280c3066d0b9656b81e105c9231614c8278917b151c19448b18c9a193c0f648af83d2079457848ad94362e0450848ab84c213841538b5908c1229e72d8f0f1cde3bf4452ce8510f6210a451cceb0b82346c68e81eb19fa16f2450ce811d06153473185dc8c4f3c2c26445f78f9a11f22f9c5f70be6358c6b28d5b1a9e2cfc6a646258c9a)) (q (ReplayFast.packedGroup 6 0x2154428884b0462120447588d903821efa596cceb0fb209a42f789ab1a8a17cc6bc891b04d626a46a089771b0a247415e86050a8a155c1218a630b8a35b46c082ab0faa388471b89a70c12289c4d68e331c3a382c27585cd0b8e1f946a64b298afa2de42ca4b0199d61f6413485ef135635142f9891b057a181413589a90486298c4788d8105561f547108e37134e182451389ad1c6638747048e01075a0bb42144ae9942a15844f6885f139227c442588d88cf71f0c6a78add04562b6c69b8adf15c62b5c4168d7915ca29d42a28ceb0fb209a44d58d450dfa25bc38e826315b209ac2708b33135225b44f68d8508122474178850b09f209945688a4b08e6057c240857b049a1cbc4b9867a85e338542998ceb0fb209a42f789ab1a6e35142f9891b057a181413189ed1de63a3413589a91a82355c3fb8ad915ca25bc18d854515b63c5c7a28ae9034a236444b88911132080c6b68d8105561f547108e37134e182451389ad1c6638747048e0109820eb401d884905e210743d8820907692ba655f8aab85521f923e1c22b15b634dc56f8ae315ae20b46bc8ae514ea151437e8f170f9a1f0c67587d904d217bc4d58d371a8a17cc5718d7912362b6c56f8243114626a46a089771b0a247415e855704562b5c416856b02062b9453a85450dfa3c5c38e826315b2298c27085c51c2a35b429989ed1b0218147468ef308120aac3ea8e211c6e269c3048aab15b613e4132870f1496299c404815f1532120455a86bf095e2692555cf45144e26b47198e1d1c12382c70084eb09820eb42e685c71a9a1f9406d843d08520b523e1c561142a11f4516864f0c4a3a3420983e31e8a3bcc56c84e10812385429987910fca0aa421e88d90862246444b815f16011e4667587d904d217bc4d58d450be6246c12188a3135235044bb8d85123a0af430282b11b020aac3ea8e211c6e269c3048a27135a38cc70e8e091c020eb41768b1e8d3738d44d6422b95ca2b7c56b8a750a8a2b6c0fb8ac31136193456e809315b22ac459987c503162cac34d8f4514ee142c27c858b0456089c56880ab04ba1954574469b95b62b7c44d809314ea151434d852d16511a6e56b8adf14ea2b6c44d8ad9165639342708e8d1af22b0c56e826b135233ac3ec8269135634dc6a28d4f1ab61f0c6c2891d0a66385432685ff105a398c37e8f170b161e4455581a30b2e0c2434b869b110d1e4656e8ae50b461e4411e81868f2313840498ae50a8a2b6c2bd85a3049a2ba456884f716461e441154aab82be33ac3ec82690bde26ac6a285f312360af430283cd04d626a46a08d571dbe2b941268737131e090c6b28e0114c635b41e585c71b0238842e682ab1c6e13ac70489a709e2175c3f48e5b0bb626b45554b2b81262b942a2852316532b4421e835295d310f42388ae90cd92c0656d85a30b1612bc58086be964f0a940f04b25913617fc0498b2386122c8646c89fc963f10a42be4b1d84ba15f258dc2ed10d92c665738265063d2c5e03e874495ef1b0457b4b15880e0fac18f4b13824a2b941f5853d01492c467048a8895732ae46b64b0f875a0bc2585c2ab0b8e1f542e68e2109d638dc70589a71c3a1824584ca6b144d2c1e2bc875d0b490ad656c8cff03d60ad2581cae3074e166a580c1c111b12bfe17182f095fb07843b3c7b10ecd2bee14f835c9507182c7378a828eb71d6c2404af982160d4a57bc53d15a104ce6478133191929a66478c8d14d204f257ac3930bc20e342af82b7078609ca513cae51dbe0e645134ad195a22b920dac1b511cf1fc44734ad1886a2cb421749e78122279c0288ad0926f183449b858a95df212c18486f113e12bb6296852308392bae37c827695d30de43974ad595862b4e1318ac8934b174c4d24ad186a61fb415481fd06122222567c4bf0a3e0ec412582188c9706243254acd89820eb43d882f081b72b94091812501b60bb2565c7e302292b2645885f6958f00d4562c12103ce019a561c61d11352b063fe889110c52afe38d8263106a1bfa55ec3e30ac12aee11686a903e12ae62ab8d4e956f01dc42746b5800a1ad255aca1b0d4a28a436849d1901e2742559cd631aca125e11e84969563062418d40b795ce25ac3318209016d2abe048854984aa0442120cd631aca080c120823d0a912ab602e80e695571bac73788670c2618fc773886b155321ec421879293eb07944fa4aa182b2078213fc05104fd10ae2188b5b08551e167148e2b11521e1206dc15d01b5298e6758ad919fe07ac5314a8b8fd226b2544ce1d14d526761ad88fd13392a1e32388fc86ef0dbc1bb8af094fb0a8c53e4a2f9c2a14cc517498f8076263a542c13f02752a0e742886b150321ec53ec8430f1929ee21e843b14f311cc50f4a7587d62b92539cd8512391d8e3b1857894df15143e24a6d9a3626a2334c7b10cd121a620d886886ab021c1bc8354802300440f04a6b9c6626b2534c1fd0d69299639782ed13e529466b68a5094c716f41f04a5f807a00ec42e41ff9cee39e44ad837706de07fa52ec08d06a5294670e8d8105563822496c9ad125a38ca527c3e11a8523e62b088f91429292e50d8a2d085929261f085c6948f39dc73c87310fb515be2b78ae6948b157c1e14a43926216223edc9370fb529062e3896681c3035c07081b894670f045334a319cc6356c3898d85123a) (ReplayFast.packedGroup 6 0x133c0e08acf105a0e6476f854519d61f6413489ab1a6e351456d8e630bde1bf478b8f4513420f6c2878e4d041209d418d854508b21f9213acef3081209ac4d48d410fca0aa415288d90cc6225c44888990062062c1018acd1c0209d473b8e790e6226cc3ed8647049e01040ef46c9904608e2336c8470e1517fe20b841f06f306e458281b6863707f456f86fd15ba1f3418d85610c4a11f218dcadb15be2b8c56b81c1105a07f456c84e106f214cc70a8d371e2e173c67587d904d217bc4d58d450be635346ad8add0aae35c42fc8d410562361c48e82bd15ca3d1474683991dbe3bcc6bc8a310635173e13589a886f32b743e68ac30dfa11644f685cf15ba1f341168a1b15de0de44eb88d88b9f27244e2897911b10de656e87cd0a8a286c577835311b2024c4ea852e85e300f435d4231855223f2115c8a3135107f65718ad715ca0704567882d07323b7c56f8a750a8a33ac3ec82690bde26ac69b8d450be62b6c73186fd1e2e1c7456c826b099e138426f89a91c2a350429989770bf208ac56e8d4f1af2361448e82bd0c0a07f4306860704c6090c4f68a631de623c42e38d8105561f547108e37134e182411882650e1e216c154880908261b2424042319de614cc70a8ae507323b7c2a28e630a1e08c46b186e5041a2c8a0fecadf04562b742a282f10e322b6c1788a7715be2b6456b84e112de2b944168a750a8a1bf444d85ff0c9a024c595865b0b1607f422c897b122219b43528a671452173a0fec40916420c240fe81a3049a1cbc1bc85ae8e33098c3ae46c98472080c001899c8b9f24c41e042f195be2b6427085331c2a33ac3ec82690bde26ac69b8d450be609ac4d48d4112ee17e45718ad704562b746bc8d85123a0af43028d4f1aae2b940e0882d07323b7c53a854515b6398c37e8f170a2e0f6c2968e4d05e20f3444d8b2501261b946b68d8104860aac53187d50b8e38841188ef308b20d4a115cceb0fb209a42f789ab1a6e35142f98adf04d626a46a089770bf22b642708e8d0a66385438e896f15c62b5c57281c107323b7c53a854515b6398c37e8f170aae2b0c13189ed1de610242e7807d0486298c2e28d6d1b0e247415e86050e3235346bc8d8105561f541158e21098e38744d386090d923d143aec70f15551c6656f8ad909c214cc70a8ceb0fb209a42f789ab1a6e35142f9826b135235044bb85f915b6155c1218a630b8a35b46c3891d057a181456b8ae315ca098c4f68ef307323b7c7318f170b8e172c15587d51c4238dc4d386090cf735e424045cf95b22b943fb882d0b9e27b42048adb158629dc132870f14361a9442d8a67055220245148a99150e26c425786d1134a1afa2e7c51707b614b420e855f92861662240ce8d0b9a13ac7058e1d1c6626b472e8e6f0c2618fc435887b0c52210c77e8f0f0bc60e4c1c687190786157c2f08f0b1df23b9c43386eb0bb6175c18dce01047b0eb42cc42319d1a3d143648e1d1c1608564db84ea83832b9456f8ad715c629d42a28ceb0fb209a44d58d371a8a2b6c37e8f171af220b40e0860716e2090c45189a91a8225dc6c2891d042a158450a8b29145a28a451087a90e72104c56c84e11c2a2ba42998ef308123a341188ad715be2b8c53a86fd15b634dc4168215142a28b420981c100fa181c5948ad915ca15142708ae908123a3477985331c2a133c12685611af215ac0818f170f9a11f43128f450f222ac43f2843d054a2b4427b85b303c200c40c586dd074a27da118cd4f16023d1427c82651312261c52b862515a217544f8847d087a11d442587d1110e254c1ae881b15e5085656d81c104862dc4303807d1a6e2b7c5718ad7105a15ac0818ae514ea15144b7871d04c62b6453184cf09c238544f68e8d1de610241188adf15ae2b8c53a8ae50a8a13844f684091de633ac3ec82690bde26ac69b8d450be635e448d8243114626a46a089771b0a247415e85331c2a18142e2800115b61bf478b85571ada360415587d51c4238dc4d38609042a353418d822b1c3a38cc4d68a271e8a142c27c82650e1e16cc42d8a6714960aa40f0875d02be00c454387ef091508c656e8d4f042a358c6b2823912e608f41d281ef02821d12115cae51c12380426083ad08260bb43a2421599d61f6413485ef135635142f98d791236090c45189a91a8225dc6c2891d057a14cc30285c51ada360415587d51c4238dc4d386090ad6040c57283991dbe398c37e8f170b8e17342758e0b1c3a38cc4d68e5d144e39bc7a286130c7e0994435887b10b618a44218efd1e1e178c1c9838d056e09cc1e1855f0bc23c2c77c8ee710ce1bac2ed85d71c020eb406d874483832b6c69b8adf15c62b5c6bc8ae514ea151467587d904d226ac6a28f17045607042968a7710ee2b4419f8f4511da10f4238847308de08c42b5810315ca151478b896f04c62b6400084e1150e38542998e8d165a2b74103820903c200c4346824915e226741a98041042a0f62118cb290486228c4d48d4112ee361448e8ad909c238542998e8d0462138470a8b2c8463353c58041c184562b6c69b8adf15c62b5c4168d7915ca29d42a28ceb0fb209a44d58d450dfa3c5c3e18d4f0cf6158450a8a2d08262b642708b331c2a14cc746826b135225b46c2891d15d23bcc2048b2916023d1428584f904ca26244c3862511f2173c4f8865d02be)))) (q (q (ReplayFast.packedGroup 6 0xe341574609934e1822411c9a71cb9206e4d38e5a850f0a1c4d5426984d226aa3f9cd8712391fa668e89a88fb72b2456f47d795d62b8a3e1c3df13611efe51d89ee8f73254456e4791896a2b923b4c12d11391ba609681350dd11d8e1f4818d096a1daa3aec40713190d0e1a18ae28e8f0fe455847198ad62b3a14bc27d052d1c3e51688dc8e170fb43b446fb8f722b62375c8b90e1d1b96375873c8d9302644c246b9806a13ae09081e70086019a1eecb7107b9041608284ea816f2b8c13b82cf016d07161f181c4885710ac57246b59346278233dc7e313d62bc2243c263106a285206dc123024a1f8c06d853d090e2b42331c7e3022d011609080448bdf1bd42e645e780760eb457f4199991e323435a813c816f0b2c05b4185833206122e6cadd0c46207a2e5c6f700a20442298c24d0b2900ce164803289f7158c3304481840e08243d844638c421ae2229c18b07c306240f043c38fae13aa1a1c2c312d100ce0c58032863735e451142ab9ada265213acab911e109ae29882aa8497205c4e6421990b220f450a41c5906a27640f641c187c21712082cd370fad03ee4218ee71dfa3be47878f0b0bc62bd201fcadf03822b9c572839915b60c7c4bd8ef31dbe26244c3840714ee1c5456b8ae31a6e398c56c84cf09c2137c2048e150a6603ec154843d15a2041456d8adf03820c7c2038ae701f610f456882a505522b64270882d0a6638544bd8ae514ee1c5420484df099e3bcc4c489871e862b5c07b803f09c220b42998e1519d61f6413485ef135634dc6a285f315b61bf478b88d91d1a225c448820301fa2b0c6a78d5b1ae2090c2fc88a3135235046ab8d6d1b0e247415e86051af236045318b0a807f31e4122803f038a2b6c2ab8ceb0fb209a42f789ab1a6e35142f988a3135235044bb85f91af2361448e82bd0c0a2b9c18f897b1de6261c53b8f1704c6298c30385c51ada360415587d51c4238dc4d3860904322c1c3b187990d7108666bc8f431a6e35342e385cd09d6382c70e8e8d1611071656e809110da16bc07287e2820b0414270882d0a6638541cc8ef319d61f6413485ef135634dc6a285f315b6398c37e8f1711b2225c44880fd04062b0c6a78d5b1ae2090c2fc88a3135235046ab8d6d1b0e247415e86051af2360453182ab0b8e1f547108e37134e1824240410598f2091445189a91a8235e408280911a9a0ac46c082ab15ba155c67587d904d217bc4d58d450be6228c4d48d4112ee17e46c2891d057a18143ea8e211c6e269c3048f1714c6171c240410595ca21b42d782ed024604940728747082500fe26f8ae509c628b4209843101b60564436803f010e09740e281cf03de20bc2be40fd905a098c4f8884b09c503ee56c81c115ce2b6c56f831f12f6101c5728a770e2a102456b8ae30802086456f81c115ce2b9456c8adb063e25ec53b8715080e1004239840915ae092c08282ed01fa03ec53d87f284330864125cae715b60c7c53b87151312261c56a87e515b9086608284bf0762092c47e8a7b0432191c01a841f036100fe3f387ed022a07bc046803f03c1070656b8a750a8a2b6c37e8ae5038209ac53b8ad909c220b413a87e50122095421e85af13ce2b44291893684eb2b8c56b8ae515b629d40e0826b15b209d45998ae50a8a15ac28584f90aba2b444f4843d020909d656784e10a66385467587d904d217bc4d58d371a8a17cc63c8245114626a46a089770bf20e6476f85451cc63c5c56e8d4d0562155c4f48d871de6041448e843d057a2b4430285231c9a0f3453185c70b960aac3ea8e211c6e269c33d426b99d61f6413485ef135634dc6a285f3038231e412288a3135235044bb85f915c62b5c76f8ae515be29d42a28adb1e8a2b6426784e109be3854299831b09c214cc70a84df099e2b9453a85450ad635e46c2891d057a181413587e5012210f413a886c84d735e42b584e10a66385426f84cf15ca0e6476f8a750a8a2b6c7318f170562360415587d51c4238dc4d3860906862b742b584e1105a137c2678ae514ea151456d86fd088211644f68ad106a6146c04987e304d615844e589c9138a169c29784af04ba245a1a1cef3020a10f456885230a3639343f18e5b10da39bc1a186131cee0dbe74282bb0c5217941c682b704e60f0c2f385e31e1e3bf44218e8d10f50c6e56789a107b61f8c726886d01222b746a682b10aae361c48e82bd0c0a0f3453185c70b960aac3ea8e210a8a0f6c72684e10a6638dc4d38e5b1cc639bc3098adb159e133c26f8a7513421f8c436809115ba155c70a8f451e2e3a341ca8d7910d638042e68e0909d638742eb87e90bb626b4375863f0546219c4218ee70d8909d6568851b0fc5041620484df1666133c1ae86fb08c62a1c3f18a7b006a010c033811501a2094c082426b8a361f8c1a980930a4614b41ae8adb04c6181c27d858b0f320dcc1b785a5150e14f43bd81fd8492094c00341c195ca0e6476f8adf15ae2b8c67587d904d217bc4d58d371a8a17cc56d8e630dfa3c5c0e0882d159e07f456c84cf09c2137c70a8533063635e448d8275142a15845148a21130e25ec31289891de611f432d8ad50fa209ac6a789a9048625b45318d850b8e23c448e8d81057a0aac30287d51c4238dc4d386090902114c364427595c62b6456b831b1af229d45728ab109c23a342998e151666) (q (ReplayFast.packedGroup 6 0x251a0cdc19b07b114e612285bc8a273884287ce371035039e01d83ad01cd13de2a2850e887f29ac34d88a90bae080c4b3443b95b634dc2ab8a40810b126404243b59dd23be478885e307260adc1398a450bc23c2c78683991dba18ca1b7ce0104f10836046811881b7036c572418190462862076caf715c90216081803f15be2b941f58ae315b6201c0c080ed09f2142c568843f010a187c07e835f04c5021656b8ae507d62b442398add0a8e15ac1568ad904aa089c042820c86bf204437540fd905a1bf42b089871312099456c80fd0c2d083616a83ce81db060407684f70cee2b62076cae507d6201c2998e1501da38045718d7919d61f64134800b03022b7469b8d450be60e343028f450a8e353c2b583991dbe00fc2a68f17020621dc568833f087a23b474682430b822b640f58a6d12da29cc1e58e211c6e182453188f10b8e288c7048e1d14d6208c307886b0c52179415b82730dce178c7878efd108621ec7428e711cae396472685db0bae259c6b18239041a0d841af42d5808610820e2c75110f906064038adb15ca0fac76f80ed1c022b7c01f818109f229dc41489dd130e26245688ef315aa11c42398e8d19d631e412285c10aae14cc70a8d790732153478b87d904d2002c69b8ad718ca351409e82ed12aa17cc3cf87e9071a35043028d5d0a7217145398d6d0796288c7108e091c6e38743048a6b1046183c56c8cff03d613d44b385d70bb639647388e85057618a443d88431dfa3c3c2f18393056e09cc52285e11e163be477388671d02134410e8d4c83032b6c2ab88070a6638546bc8ae507d63b7c0768e0115be00fc2a68f1719d61f64134800b1e8a2b5c63282430b82060427b85231a6e39346a285f3071a18141e6836f0e361c7456c8cff14c607ac5368d411aba14e42e28a731ada0f2c5118e211c1238dc70e8a6b1cae0b5430f81c51d1a3bcc1da42d58fb209a40058d450be60e3430283cd048617045368d411aba14e453983cb1c4238dc40d860f1ce23a1415d8c79024e0b521b7cae50302148c72688070a6638540768e011af233ac3ec8269001634dc6a285f3071a18141e684f70486170456d855715be20b41f5803f0a9a1bf478b836f0c3e2ba47468ef315b207ac5368d411aba14e453983cb1c4238dc1da8a6b1c3a38245118d6d14c617121b7cae5100e2b5c56d81810a4639342998e1501da38046bc8ceb0fb209a40058d371a8a17cc1c68605079a319412185c11e8a155c76f803f0a9a3c5c63c8955024e1e7c3f48d431aba14e42e28a731ada0f2c5118e211c1238dc70e881b14d6183c72b8e711d0a0aec56c81eb19fe0b5627a89670bae176c2ef8e810546210c3c98ee71d1a219a10ec09110d906061218f4515b6201c4168ae315ca0fac0768e0115be00fc37e8f1702062b4421d88ed08ea0cfc0c0871b15b233fc531821d0f9a0b544ab8ad5102223641bd8693112a1f3432d85970f66144c10b421d83d62b941f58ad108de21dc56b85570a6638546bc856b0a9a3a343918255043a198a0c0cae507d62b4423a8f4515be2b6c403882d1dbe03b4700803f0a9a1bf42b08a15145228841b7861f0f9a188c16a8b2912ae11f43d48513042e1bdc46c867d0ba6235440681810d7e1dc4549883d15e50dbe2998e151af233ac3ec8269001634dc6a285f3071a181456b847308e204f44768c65048617042ab83991e2e31e44aa879f0fd2350c2e28d5d0a7235b45398a23079638242638e1d0c1229ac411860f15b207ac67f84f512ce175c2ed8e591ce20dba41ec4bd0b11085e257838114fe2a4c10b472399d61f64134800b1a0e29b46a385f3071a18146a18d5d0a7229cc1e58e211c6e182457283991dbe35341588a231c12387453588230c1e21ac31485e5056e09cc37385e31e1e3bf4421887b1d0a39c472c85db0bae259c47742d5954a160213cc4f1151503b656f803f0dfa040c57187230e3625bc56c84e1099e09e456b83ad007620b457283eb0982104c56d856b01da2b5440887f711b2212425782d515ae2b6c572807d0dba2dc43a2824d0492122c09d883c85ab2bb43c78ad1049a11c4035872e81db2b6c56b83ad00762b941f584c108261274076842900fa1e3c16a87770eea11c423a89f910da000c03081ee84f32b9456e874715ae0eb401d84cf16662b6c26083eb093a20d40768429058a09e403e88508e472b6c57284c107d62b8c2b586fd0206158456b803b075a20b450a885710a628a4510884d100e1bdc0288855109a201c37b805110ae2b6c42c861f12ae1f3431188d90ba62ca423e88d5101a1ea433e81810d7e1dc45528a9311ee1c8a42ccad715b60eb457284c102062b64267849d163e097408a485595ba151c42a861f11b22ba456c82a908022ca412684290dba01ac09d8aed027e029242ac85310ae2b5c1d68ae50982040c42a8aed00fa1d1456c84cf0939215656b8ae507d621dc24e83ce90a310f416a483d82be10aa41acadd0066078410482fa900f138456c449d823e048c0908b1285f72b7412a82fa876b2b941cc8edf10460ed4307849c876b0e647a285e5056e09cc37385e31e1e3bf4421887b1d0a39c472b8545076a3932378c2db15ca3bf41cc8f0f0c5e285a006c00f001a201a2fcc97f0de10af62fc82bc905f246c15e45fb8bf217ea1c6c91b0bf50ade1c682b6855f) (ReplayFast.packedGroup 6 0x7f656e8adb0aae353467587d904d234dc6a28d5b1ae2060406b8d7914e62b640f582430b8229b46a082b114461f5470a8533001617d415e86051d1a1bf456f817f093225a47a28f1714ea104c4d683991dbe388471b860915b6382c4c28e1d11da29ac48c842b086a208c726815f0a5a39bc72b86130c7e39ac435887b10861e4c77388671d0239e420d88c7135d060656c84e115ae14cc56e8adf02fe2b9c5ca89ab01ae126445d88b915ca0e6476f8ef31e2e385445a8e631d1a3d0c56c81eb1a9a33ac3ec826900162b6c69b85571a8a17d46ad8d7103022b7456d85571a9a33ac3ec82691a6e35146ad8d71001617d413185330dfa126457283991dbe28444c48f1703d608644f88c79024e09142e08a6d1a820ac43f982bd0c0a31943cf85c7132a1f540fe41819c0217ec302818115ba1bf456f817f117622e413180d7093228444c487da830331e412285c114da350415887f30796388471b8609030229ac70e8e09132a298c2e341fd930a14120bfc0d715ba25e456d40d7905a035a07fcadd154e17ba06bcad909c21bf456f826b01fe035c2468a2d116e22cc1318a1481db0f2c28940d7891a26c437e8adf04d603fc56c84df01ae2b6c56b8ae515c6151425f8a2d1436101c56e8599074a03b40f282490246094c003877b02fe07f428b841708020aa41a78117023a255c028837a83fb2b7450d8a9f142a261c4c484870c42118c3cd859e82ff2b7455388171396211446a85a681ff2b64270882d0dfa2b7c246826b145a00fc50d81a9136225a420385450a2e03fc06b8ad902fe09ac57284c11c021bf456f89b1091a00fc4b48a2d1436101c2a2851708820e6476f8e8d0a6603fc56d8ad909be3d1470a80d71e2e07ac56e8ceb02f2115c3bd8ad70fc6246c0fe80ec82ff2304461844b15ae2b8c5728441080e151428b852d15b6137c0d48add0fc609b448d80ed115e092412980070ef612743ae817f0b4601f44678936893b11644e589c511ca0d4a0fec8af03f9115e56e8adb0aae35343ec82691a6e35146ad8d71001617d42fd8d79048617045368d4114623bcc4e589c50b4d09ae1358ad688830fac4d043bd92062414422426b95b213842998e1515ba26c456d85571a9a33ac3ec82691a6e35146ad8d71001617d40f586fd15be2b94362848d134e090c2e08a6d1a820ac43f982bd0c0a23bc7268399105a3a347a28f17072a38041e58e2104d60ef4376831a84d72b8c4d886fd15be123436289a711de393456c84e10a66385456e8adb0aae353467587d904d234dc6a28d5b1ae207ac57283eb09be246c38c84cf01da094c29a88af04921274003877b18ca090c2e08a6d1a820ac43f983951c020f2c7108e371036002c2fa82bd0c0a0f3422b8e8d1e8a049c78b8c790cf6074467f889d0b6e09ac22049a980760eb4074469f8fc62bc4129811c877b2b743e6822d136626a44a9869f12ba0ef418488d90cea2ad44e189c70a5d26a61168add139a212404986990d5228241bd46758cea2b724b4c8bb1172098c4d446ed9de638dc40d8e01079a385476f8e0912d238747318a6b0a9a395c37649a7917622e413189a68d8b2b5c5718ad9091a133c26f89b1093a13842998e1515ba2b6c2ab8d4d19d61f641348d371a8a356c6b8800b0bea07ac12185c114da350415887f3057a18144dc88ef1c9a0f347a28ae50e323a341f5803f0a9a3c5c29a8457123603b44578a630492094c2e38007132a1dec3ea8e211c6e206c22085059af210ea220cedf0c1e21ac2998adb1c2a382c70e8a6b1cae39c43768e85088221ec218884302be1b142d18ee70a0a219c7008e8112a2177a4e6c3bd109126e64d88ae515c61c642468ad907d6104c56d84df099e00fc56f8add153e277424e89db15ba2b940f2824904a6001c3bd89b90f9a27324edc91b01d92736311859e9373094c12483eb0a8a045420481d114c926de1d289589367241440b884493632b644d884d715b126c678b8add15ce2b6c53b89ab15ca0e6476f84e11c2a3bcc3578e631d1a155c6a68ceb0fb209a469b8d451ab635c400585f51e8607ac12185c114da350415887f3057a35e451187d51c4217f44c289ad94c610ea4d5cae7153a25d24aacad718ca25524d4ca5b1421269e52d8560934b005400980170e5d267671b8608931b259c2ab8ada930b382c2638e1d0c122a2c0c0497f95ce0fac2a2833e92e72b6c2e4897292f3126404286af007d25ce2ab896692d338042998e091c6e182451748e78d1a239a150c2cb0541254670a853313b5250e16389b8926f297c077491d8eea1f0a48dcae3074a166248bc3a50d812436372892691ef350415848f194160782376cedf15ca183c73886ec91df2b941f5890c8ddb21ac376443b9a9a10ec56e48dd80fa15ea452c08d0b5d0ade3d9857c84e70adc13946ed914a1bb208cc08702312356049886c908b2b7431187cd11b212bc2cf47258c52395c3618e7110890dce1b9882683ff256c0ff872488af14b453b84569147056c431489d9cee39e4398880b06ee0924333872e90b30aa41ab485780762c3a42ac2a9102e1f92428c309005d213e427864090930c2433c85d3062920f63ea8e2090530824038481d96e60f22406c54b1039201e35f85aa8583171413a42af855e0b023b8c7f10af51c8e2a589488def0ac4511461782be))) (q (q (ReplayFast.packedGroup 6 0x2b941f584ed95ca07bc21084ec947f05cc0b8852e801328fc00449ef80a21f724aecae5096a10523cecad705da27bc0f7400992ba002229bcad909ae1e721adc2a9102e0d6a24ec53709392aae3c38ae093bb05740f1837893b32b9c3dd831e8ed706343b540fd81fa2b7a143c2871a2209a43ec8ceb1676344a4a5cad715c22b8c1d5894a84f72b5c01e827a812f025c56b49b98f9a195a43fc263137110de095843689cf043443f427589ce09d23a5c74b15b1112e2258ae6888304b42204807900e2b6a125c107049523b64768ad882cb059456c43bd877a2b7a2b3c56715b126a64d48ad6936f26dc57140e781ce2b5a27bc4f715cd0ade15b8ade916722cc4ec47c7916a2772202c405040e1f1a2bbcae70b062e5c2bb4a6194c22b9a40ecadd103a16a2055c25d01550136167804c916f2ca456f426d917209b230fc8b70c3d0f96087813515ce2a6c1f2475f80fa29dc3af4a85909a3802519c03b0c91089e12e87cd044d1a8e51a86a286531bf451d85530651232612a84b68aa3154c204453f8aa214fc4574805863a0d6a36dc6db10091ab628e8a32896f0244013409f8aaa12da04ec09f0139029e0ee8029014d09ae1358ae6871f0a4c1c7463788d22cd423243a9827218da1d1c3f10d5901b61d483a3115d0186036806104511f8604c80690451185e1d483a30d8113b61468ad0886b13b4318432582e6185a190c321064a10d209dc42302ba107c19982b30fc104e609d8a850272108231bc9010c6e10823dbcad7116a2b8c5708f170e9d025e57083ab00ee1bbc3a28335012e1eda05dc8c901761192377cae1075601dc19844378dde10da13ec27d1189092e51d824a885f0a14217412984a604a4003402983ba00a40ea4aa585da08ec3f149db93b62852334c66915272cdc0eb4a8b86ce0cd2543c077105129fe0518adc870b28ec1c247038e2e1c0a373ce710bcb184c43586290bca09cc37385e314f73c3c77e884310f6297e1ea8e8489ab135422f492984b6086a491c92312522bca525c125022d29062ba8ae294630cec0ee80290151230646081ee945f2b940f7828b0149176e2ed8a279cc618fc43d8ef31dbe210c77e8ae50c5e0e6407d427584ea288a0e6ca450c6a07342f048058f5e201250cc62901f5131e0f78421098d285e12a8236900b201456d4a0983c20a1421649f995b2191c0f78167100127de0b88255046527ce028888293e32b5c0f1864705da27be03d87448ccf0634333416583c605940ee48a7914e2b9208cc11f023127b603b874493d70aa440883529363078c0f38647053e26c24f3c751156e07824f0c51d14cd207e56f87a90f92165a1f3c1db02e60f9c56e881e8aff2b7404882550afe1fb2461c8c315cd276e5cf8a1280df01bc0308358939b025c0318358938f17ac56c8cff1a0e17ba389cd4112da357438949c3854a0d72333c4b50ccd06e65168a2b037126e621289f0936b0a9c47e40b180a202c24d9c42115c926c650f840084eb090c2f58d0714da350c274827515b50ff615283fd133526be1228a62927b0a9449e49ad8aea1132197cadd0f9a0cba4cac07d00ee162a4c2c6cf0c8d25e63208937811a21b248cc11f13e524366a783c28a93022c2a44909851a191a483cc79024e16fa481ce0112a10ece1d98ad68d3b0fec41f40ab81261a7408840a181560284114457f95ba05942ae40a38afe2b9a02bc68d0146015a472c82d14762392477c31d066523b60f3804707cd239640b89571105237e341840091ab20b451684b5122104be21086c10086094c09781148de33bcc37848c38a8e0cfa460c421053a11a244ec047143d13f656e817109f9221657185750eb121fe18788de908b013c58e8114816302c40ea466984ba19a241dc08f08ad200e12d84768acf09542b3475d8dc2201a30ac6f50c291d2e0b686fb016302c40ed472195ce29dc135470d82e220ea376c87f15cd0bae58e8110839b0e6478541cb95ba08240e581cd05d51b1677983990e95065e17489e0832b065c0ca466982e60752310c7af0af9180656e825508ad17be0f58a6c8b6f15144844513809e2aba282c7c90af9131e0b3883a893b150c57844998282019a231c54308ed115e56e854702e2089a117cadd0a8e08ba225c54b067d11061878802801b151400640bf817202fc17f442b82ce11cc39040fb9cc61b9431f8867054603ea0cac19503c1105e027889905fd0ef63d78b28858334dc6a082c115b509b64c1858e84d715e45d08576846f047c442421984aa02443f64217875a07f63d8859a834f06a40d38a1a8307385430286011c5238ac4548e21113e0f2c38681819ada1fca06bc82d01ad05fe1318abc8207061c0f740d795b2138406b40db8cd2078206bcad715be06040bf80d709322b6406d8e150a6607ac67587d90dfa28b450a8cff1a0e29b456e8d4d04d2351c6ad8713001617cc6bc8a73057a181442d81830e3a0ba47318e8d12d23d1478b8adb1a6e090c6a08a63056210ec5118e0b0faa131c70e860914d6208c73786130c7e21ec2528ae51dbe13044218e010f26254448640db95ca060406b8ae30ad61bf456f8add15b612640bf810315b207f47318b93116622dc1de89051206241c47f8263111a0dec50a8a11095e014451484070b3e169c12e87c90f9e05cc08a8111042e036c11b89b50c35) (ReplayFast.packedGroup 6 0x9dc3f28ad9016a13ea2bfc59315362a742aa857f15b1192e49883588b3b1b6c56d45938c9a2e8451d859d04c615842ce88b10c9619341318ad914762b8c5d08a95151a29044b88a1d145a28ac5108a2915ca06344ee88b715b609342fc87a9134a0f041c0895311b2221c42489d30cfa1a3c4a387370e82164c497866d15c119e6126815f0e4e28ca336c3ab151516763258a3b0c9a193c52c8ba1026a20dc136859d14362aaa325ca9b15c62a7456e85550d8e19e4336850915b2192a363c8b103f21b1c3268a410c9e273c0bf464b95c6013437d864b15c91bee00086fb129a2b8415486ea8df72b8c3cb87df0df11b1e5718a9d15ba19b434dc2090fad19b65bc864d153629645268ba1152a15543d5827715c220c43368759059e0b2c57286a315b21d1c37c894d011e16cc154835915b6265455f89310d3615f2336ca9b04ee20c43d58ae10c9a29645268ba10aaa09b445881f90f12050c4a485b3055201f41318a3b143a19b446c469b856e1ea4356467994b22e8428587ab0b1e2b822c3ca410e4115ee38b83bc888333fc143800b0b9e351c2f9824314c6350c4bb8a73057a18143048e371c421f541608a22878704d41c184408333259c1e188f30331159e7278ae10bbe2ad229dcad713d900ae0158059079d137604389cd10d9111656c88af031a20021c8cadb0b4615ec3d9831682f329ac34d89810bad056e26e8476828f051c0bc8831059a0c244e089bf0722051c0bc8831059a0b1c18489bb062a2e2c17e815b13f61aea1c8c88d0552205c52e854508990bf60f887fd0b0e0bf449988a4828f051c190c18d15b1051e0bc8ae110620b3456c84d706120c54028814703e2000c3ee8a3b0d8e2234154808d11ad051e41882cd028e0c820bcc831059a0c2418a81790ba20c8651d867882f328ec41882cd058e0c2418a80510c821bec12e8ad909ae0b440ca874b03f22b941f489c10cf222340ad82a91026205c4eb81ed0ace096c297809302ee05e42968321140211f2190c6bb0722218457083b305260d4c19883390a7611141b084ad064105e641882cd061222344eb881710260aa40bc89c1939e2754446417990620b3418483150cf2174456c84d7137e01440fc85670df607b412e852f012605e4530854506a526fe4e489c1111926ee4df89bb111912ae1638575095527e61548813133500760c6801d0032005426b89f882df05bc0f04a35946a288450e4b3b9062166a376cae7116a1bb2549c03303c1075654981d49647226415f41bf837e33fc6888b2296731c4c5394b3595c627ce1d985989247095415844e5965a27cc08844d388e211cc17681150fce0b52180c6610601132e26584d315e1118e2728462817b2b6429288bd017a029a301c9231ced0a7614e84710c6d17f62fe860313023882599c54512412cc669b87128b7b090c2de4b0996122b8a597c56b0ae22bc2365c82d0d952cb60278110965710642118378855b0bb4156829f08012c9608f808702392c862e78b21160123be00e801711de2b820a1cae30c8209da060cad90092159412a8091028502e605c80c106b92c8e6838a6c863735e453942b185620c6a590c2c106352c767a2850d1e852c4e570821b06652c2637c879681872b840f7831d053e0ce40618400815300a405481dc9563006c00e801715ca148c5584aa3855a21b207dce631c9e395c7388a5f05761cf415188430c5603ea48bc3b1122d240610d831d049204fc48049df92b2246c4ef405781d201ac02b47b58f6a23743a2400d89c2003251ccd5b1ae1264e70a843f8a662a2204cce091a9a2b6c69b843b0b8e13c4584843e80cb019404c835891d315542a58582845f174c47440a795ba05c4014822f08ae0194053470795ba1f3431187068fa3101c24789928b032a8c3e88a390b01248e4918e789307109455c44f38aaa13ca0ccc9610331167618781ed1026167442088d88dd3260c40986e88aef14b42918576961f3b7c42146f18a46152c28c42a1850a0a8223fc52d0e2911e643d8867094a1bc2156c2ad08f211fc3f14a8b95c2148c3c0483b95c201ec54547b990762b720b5cadd02d61ee20b4c16908cd2c2e0b9816b03c207dc34281ed061e0caa584c98114d5227e70e8a6b113e38aa583cd370b8a2c061218a628d5326f43544a3195b205c426b83fd011206545184aff8aa61f1257bc41509da006c3ce4af583de102457243038a8a0c0a194cad9054a0ca2459c16d06911aa62ab820315ba000c4b081ee852b25f4459422d845a1aa414a802e84532b7c38b87cd0c41025656f89e5116d018e0318095045123de56d8d3711ed10c6572815907de10c2577cad7023e257a1abc29f06c60d5a053c0a702ce07ba576cae107560dd2575c2d104ed265e56d8d3715ba35342ab8996959f15143bc4027811a009a277c5b90d9501fe1d5879c80eb01d403f84ee946f0b4c1688acf0c8113b620a84ec8da328dc51e86d095d30fa426b87490812131c1768ad580860452567c16d07e52b36169875091d3225c18a43f383c20fcc47441bd83c605740de4ac98fbe078253dc52d09f2160a379c8970de5159656c818b04aa01242b2476587d21d9237fc5ed0dfd1b0e72b8e710c2621ac3148a7b0d852ae64bd8a3b1421041e08781070f1325ec51d8788913f29ac21f889f1c512ad61ea8e809563)) (q (ReplayFast.packedGroup 6 0x22ec1318a5b148212845168ae30ad615c427c850b15ae06440fc818505aa2b5c239813901d603a401a803103de1b3c59385ac85ab1b64160864902be251c0b983490dfa269a164c4470dc628fa160ca2d006a00c40f0840b0d9e07ba039cae5116a398c0c28adf02ee22e445d826315ae2b641218a6314b201cc4b889690dfa2de41f58ad90e9215142048ae30e32166448d825f05da1a4451f834908de245c457824904a6001c0eb806505a9064612688b680eb0b241b1407395ae3a345718759072e06346bc88b70a66093413b81f90926190470a8ceb0fb209a4121822b1a8e350c4bb800b0be638042fd860514e60f2c7108e370c12135c1fd8ad70a8a3bcc5728edf073210243a489a50e5e256c16086cf00e6182c511820910d6382421d862904f2240c41186e51cde219c7428ee710f61b144218efd1e1e13241c98273148a129c31986310bba01d4726417795be061452d88b5117622e40bb87bb0e3a260c43f819107231c743ed419195ba221438e8983084a290400f871d147628745168ad7109614c401e8ae511b20aa439181911316050a0bbcadb15ae22ec52c8adf003e22e41318177030a22d41c8801f04c614c441883b31062152c0fc8ae30f121904047843887670ecc3c48ad90cce2b921d9c831003e098c29881f915c61e2432086ab09522b94367872f15b10e4641687890657290413b417795ba1f343d386f502ee139a0a9c16d02a506161d981850f7607cc45a893d0cc202441c8860115b1061652d88bb11722b7c342864514822b6c2ce832b0f5e2b5c30688cb119e06141848397105a1b7a1d9cad714b62b741d988b911762b7c34283c314820e5c5ca8a2b086e20b42ce873f1196130a1e1cadf094218f4395872d128e1d4c2d543b395ba0e4656c88b911762b7c34287db15ae296c48c864515ca27942ca857d003e09742a28ae88717175c2ed428189ea0a021b1c3ab058a0cb601d82e483372b643ce89f104aa24d4021819a861f0954272430795ae0eec07542b38c5a0f5c13f42af8d561d52148cad904ba05cc33440e39482038c4ef41918322050a140c98d121909ee027854884bf096c2a1857108ed07ee457867b09760de20e6cae502b20624453890906f105de39b85a882572b9429189dd031621bc50440df95c60b0c58140dd95ca3b7c773874d0bc60e4c0e68272813307ec570401f803e2b8404c8a3b12f613ec4d3881915b5007e04c8a3b12f6037427d812b105a041c55c8911115a1e6c5168ad912de28a4572852304be037c5718ae507d6007a06fc789116205ec0bb8ad715c6277438c83ab0f56166c281857115b627a4345878105da19c453280030086232401a8249022a14bc2cf806702e61afc257877b05e62004407888901be09fc0e189010bb20a4c595829105021d0c13d8b2f10c608044a5401f81322b944168ab912f628ec456896f15b224445168ab1003e01f403acad713ba0bb41d58744803f000404c882d157225bc56c866d0a16007c15789e715ad012e4ee82ec803f037404c897b105a2ae43cc8ad9147622b44b7850b055e204c4888a2d020e007c34a869315ae0c1c55b8b08803f2b94136852307161a2c2858ad9009609b4572852307161a2c2b585710a0600040f0801f00ea0ce41598ad106c204ba157c7f502da161203ac2930dd20f0c52984dd0c8e06d2025cae50a46023403a886d0c8e13b456d80030ff6012c0af87710b42294c3b986be84bf02645728523105a2b644888a2d051e2b8c5818033058a0e542858509114e0784046826715ad04ae51d810d025604d40bf409995ae02645708a410f5507ee1b188388387094c12d8b128203094c12d84ac819b136423b409981ba2b6c53b809902f61dfa04cc7bf01ba2b6c5718a4104ee0b1c0808ad70f0e39343ac85331c2a380469b864f18f209142f582691a8a319409389c70e26033447b87f30796388471b881b1a9a155c2f885f50bf618141e68959076620c40a78ac115b2246474689af0f2206344cb85c71af2259c04c89511cae177c7388e871142184c43d8867094a0b6c4bd81eb19d639342998e0115b6155c53b8d3719fe097c7748eff0c5e2b9476f89dd0e9a18d440a88711cc60e6478584c907260abc52284a70b7639e4405841b118e191c48e41478bbe2282080c0dd15b6040445a826d03da2b9438d8ad7148209dc57181f90c82037437a830f0c2a09bc0af86d715b22b8c4ac83b1123612d40468277031a27741bc81e703ca07a424e843903de07ec48c8695028d040656d830f14ee2052066cae514822b8c13b854b12b21aac04880dd07e21acc0e181f9109e01f425a8ad9148214640808adb14ee06343e389f704b203343bd88af0f85070e5718a4104ee1aac136895911622b5c56c821d01961d1c42740dd81ba2b620b5c19307e503762c98a4115ba152c57182770d5625642ae816b109e037419684550a31037656e854b0122164c5718a4104ee1aac0b5884f00fa19042ae895905a20b4c41882550afe2b841368adb14ee2b5c06580d901ba0fec08b811d0c9e1a5434980090396070c58585690376057c1c8442f885e2b9208dc0430235164e56c859315c219dc285866d8f562b5a2c9ca3b12f613ec33b850b15b625c44b488188aff2b7456c86770a16081c34d44fb95ae2a6c54e8add0b2615542bf850b0122) (ReplayFast.packedGroup 6 0x24ac12585571a9e2922206c4df0da510163f7877087e7130447343e395ca2b7c3d883e105860b1c51d81f710620f8c3d882c70e3a0b0c51d883113b621341f982a9102e1c8a1f1c3e314362134202817f82ee05fa202c8310e460aa41f9c8d9111201442a48ad887c32b8414785230ddd0f0628e83c10b050f5e0f58a48823b0954048811c8797191c57d83c38c8e0dac1b888ae876734dc140439595ba19843004363848a25b2195c5bd14910c961f580a48603355c0c042fd905a12520e5c1cb0fd20bbe67f8538814f17c405340bd801609142f980bc8173002c12285f300b602e216ac00b048a17cc4b680b881f703ec57042c98f6a2b6a160ce3910350abe71c8822853738e430442959c6e208a143c7d50bf909a63ea8e2284b30f2c2fe42519ade1fca125cd6f1445091e1348d44848b09a46a3400b84d2002a121c79f0b8908ae3cf85c683f71e7c6a141f3848617020ebc2430bd5072e12285c0837b023c5184169831a28da050cadd014205a20d9c62115bd064e09a86fe82a706240a941858af62b7a0bbc833052903be086824a81d70c0457340738486271c12185eb04d203aa029cd79048617ac13489c700a620bc53980ef00e5053e63c812709d104ce38b8a2b13b5044e2ba894281df33fc56c8c79024e2662074cadf01b233fc14380e9138e03ae0298d471af202f2074c2450af631e2066c5cf19fe0a1c06640e38c4a1e9a06cccff050e173c0298d79105e29cc066cb0100e5029e2f980a6817b20bc69b8b38817329cc41740a7967220ba043c2450bd501ce6a38d4312ed01be0b888aa80b72b746a685571471014e0058d470be500f626081bc804f31e4093829a803b007456c4021829e1eea00ec01d172a296c47d401d807a14340138a4100a622d45718021019a06340c2801d01362b5c3f3827709260de40f281e90c8e02e4071403d804e29040298ae300422b7c0c288bb117200740fc87bb0bda09dc56b89b712b20ec43f38a41081a03340c6849304c600f400f8ae915c900f6298805b007a06cc3fa405b848e2b9402881590ec207ea00ecae30042009c02988b500b6190426e808d003a1faa02dc32b004f2b7c56c8b9514b623ec45c88bb004e20b43c4402794b622e445d8263094228b402988b515c6008457283eb00b600cc141839509ba13e44d8840b145e010c01383e107b1016e57283eb00b6008463c8245030a298c52d88b91176098c2508053045622d46758a591d1a380429989a71452288437e8a3d0e9201cc152806f15ea1372039cae507d61d2470a87d904d2351c6a18977001617cc2fd86051dbe33fc0f58f1718f2398c3f288fd0802117c56e8d4d133e2bd416487f302661f241e584511c4235e471b8a230c1238243058e1d10d629ac4118e6f144e25444b98c6309a501be26680430312062c478405b917222ec1318053116a2b8c010804f1416016c03786f9105a269c3c486fd15ca0fac153852713660bfc02c85c280df07e44c1800c80b7021c4e6811280a7016c27c8509116a2b7c12e88b91176014c131847d003e151452d84a1145a15f41268ad7004206144d38ae50dfa102c56c8b0d1232102436a872f011a06240c581c90e02078202dcadf04ba22e445d805304c611f400f85450afa093456b8ae3004206144b8891b0b3225a41d88ad90dfa29d4572825b04a6246420486c10e921cbc0e4834880a72b7c12e8185004222d45718a59172a290402d847d003e09dc5758ad7072a16644db80531482097402d8ae3004209dc2cc8ad70afa09340c28a5902be124c25481b3019e036456d873700de1aac202884e80df167c049806e80a71e44053825d15ae0ec42be824d13e605cc029817305a620c412e80cf01b201cc355807102d62b92039c035007a05cc56e806f0126021c2cf8adb095e218c1498ae501ae1d92037c86d15b1014e0398add09362b5c0b983fb0a8a0b4c22f846709620aa4572847508e62b6c17682ef01de168c23d806f0eee12bc0f7800305fa07840c9815900a5029e053825515b1029e2a2852f012610e456c818d10da012c572407387f61514128880d04b20abc07284cb15e2119c2368ae480b72b7c45d88b904c5008645d88b915be098c01088b10cba00843dd81f31176109456f88b904c605dc3ed8ad915ba016c039866107fa0ca44b4407382ee00843dd81f315be22e445d82630fb62b6402d8add084a15143dc8457146225a437e832907c202f202dc50d0f72100a010ca7515be22e445d826314b6008451684a10f21008656c802100b607e456f88b91176098c2a28ae300e61dac32080a70d5605c4047822708f901ce45c88bb15be05dc02d81f904c6269c57280a70dfa151457181710cba0ca4292847708de166456b8719074a11f445781dd03ae062c3e68072814f2b742fb407383960782010c05b03f22b7c45c88bb04c622d40bb85450a16290423e825d0f9a2b6456e8457011226c44d38ad915ba05c43dc85450dfa0ca425881d7014e00840f0405b95b22b7c45c88bb04c6296c0398a41094228b4571856b0ae213e4284850b15ae06440c28b7903f222d40bb854514b22b9420480e9105a0e944b486fd01d611b4237891702720b2438082c10c9227d40778423031601bc05281e100b6010c34f40eb86920c9421940e9916a05dc2a280730a122b942048adf1172))))) (q (q (q (ReplayFast.packedGroup 6 0x8f457144b389ae08e61fd8238895b34dc14444ab949e33fc2df42c9859207ba0f4c47d04ba0f640f48aca8473063411c44a980a21bf40ea44a78d561d8a083cae712f60e8408389d889470bdc17c88ed1009127637e87bc893301440b981da87ef070412543f395ce110c41688bf15ce25ec1f287888537353c14d43a388ea1b321a0c1eb149d0ace1f9896682fb21cc44083f682c30584340817d0566163219ac2510aae0602128ca4f04a10b361668575074508fe13481be83cb2b941cc8edf1102385430283cd0c1621ac3c6884310f63a14737850f107a0aac1f9406d87b2079456e81710a8e07545728ab109be148c32380610fc20cd40368617047e0d02249c2cd09b5123e51d8abc891b1c5c5158a14890310ac460436790e622041b343f79c560fda128cd4f1aae0fcc128447b8a82200a23bcae1076e01dc19844759c1203920cbc5d5032d0a6e527829a88d31a8463c445f831e22da1aec9671c16264a199c33307b215141e1835c88af007c2ca406f8aa601ba0f8c5f903e104c62108131025d10ee21d856e87ef385454442a187ee0a8222ac18f031a2ae2223c3d903ce2cca19ccae102b20ce401c831c887700744f4442d8a8a0fac28b40e584d20392214cae70f761c821fcc8bb0e410fce69b8a48878b2b8472786c2874328ec42f43679c563854076436187f2229a1a2cae70a8a0fec28b433995c20a3c291833886632b84147852306610cce22c845d03a90c867a2801f1e850c664358e710441046e2a2840308d1005600b801505da046a181cae515b200d400b801500261cbc324818d031e0c0a189c40712de128c5084305880e123c181ca2d09410bee516834485d3113400e8a66858315d41e2429b9aae092a135cef3052a03c473785e484433b7c57281470bbe219c7438ee7155106566bc8ad903d6173c5278b07049505a625a89dc826b15e4135855515d104b60e8834880cf0fac204404783ce011c033410195c609dc49b86f881530884112811081371ecc3d483d080030a6c2a282c110560fec5208ad90812000429684ff0a462b8456b87f70dd60aa440489f908022b7404d8763031a05a44c285fe81372b6c515873f060a07c435f86e10b561ebc56f400185362b645208303000202a402f810115b50006520829b06061514087813515c2026c000805f13d61da44ac838306320d62000c00115b2065452084d70a8a0fec08781350ec619040b6869d05521da41c18801127626c204dc29b15c20004174836706ca0d8456b809a82030074087812d04ca1bac40c86a681530fec2a28a410dd60aa441f816d0c821d8a04dcae107562b64377819514820c0c26b854507f60bec320816d013602a4080842c85f729041d042e986662b5a160c4b307f612342558320853709b45708a410cd9051e0a38566852311845ae8464851723140f042798b3e0a442d34239897212aa0f9c99d098a0a6a0dfc4f104f20b0472b81a8836b0f3407841a99de61b9c07841a58c16382443582690f1a210c43d8e851cde039628782c109890156587878c804b015401240d582422b52059c8310e05022e0f987e9010b33fc2de407995ca12043d883e3047a2b640b885710ad6022c56d807904520bea03cc83109020b0c16387b101020f8c2a38adf047a2b640b885710ad63a3404580790166255c0428adb00e607dc78b8e15075a06940da85330c0a0fcc2998d3719d61f6412384c100760e6420381711af2151c70a84010a4a0aa437e81bf03a2138c4d188d90e26350476f896504ca2a141898a73160e39347a2894f01ca0f3428780d501e225840d441b5834a34dc67587d9048e01e420383e30a8e2b640b8861b1062120416182c70f62020456f823d0ae215ac6bc8e8d011602cc4ab808515b601cc0fb8f171c2a08e40da856b0ae20eb41f941b58802149415486fd037e138c46c87131a822a145398b0704b2253c4958edf098200ec1cc84071c2a10044b282a91c9a268c46c83cd04ca2a147a2833f1c1214f470e824905821924078815d125906a65288a6a834b130456c89dd1062120416187b101020f8c2a38adf047a05c42b8856b011601e40598957010a101c07281910e5d039625884710dfa138c20082a9109a2362042c40703ee1c5c38e8263140609940d481a511b2220c01d896f067e2b9402883e10c36146c26089f513ba2cbc18880d509620a2c04240d58c8e12640f740b380f2101c24087b107c62b7c11e85710ad62b640458adb0a8e02040fb83ad011e16cc2d7807d01661c5c38e8265007625bc4d8833f15ca14b42608404816712040b88547011e089c2038adb0ad615c423e8625067e0394572861b163e0354578824f016608ca03cc83109020b1c3d883e315be08f42b8856b15b2022c56d83ad14ea2b9421484810f620ba42d9807d07c629d4572854715b22b7c2608adb01021c5c01d896f13621fbc3f880790a5a06d203cc07911850ba656f8ae50f620f840fb843b0e3a1c6c13182e91022064a21dcadf058e08f45728a7507c62b6441884810f6215c42b5808b15b60eb4214ca110dfa14941f9c13908522ca2078ce4d15c23bcc16c408b95b61524543807101162b844368aa314ea031c03e86010a8e27dc29284cf03a2071c3f180f101ea230c410875f07e62b920eac1d515b1092e69b824b15b510de154888a8497) (q (ReplayFast.packedGroup 6 0x13b44928415168a0c9c1a68b2303dd04ae56b893b094223ec5168779092a012a055ce4f01562b5c49d84c109960fbc0ac8515034902ae70082591dbe0f34305886b015631e40e58955149e2b5c0938c651d1a3c5c73189230cba35e4704847502f605441378e6f04ca22a45088cff110205f44b98e15071502ae06a80ab14b63d0c67f812a815731e467581cb03d6293c6ab84a1142202ac2548f4302ce2cca137c1510ca2194c16f827e834b2b5c265800f03b105e65728edf0732028c570801d1e8622ec5ca8e4d01863a3463c8087001633ac0e582450be607ac5718ef300a23c5c56b8c6512aa049c5578a4f15ba353402d81190aae355c0c082bd034a31e40438ceb039609140288ad7155e016c00585f303d625545278d4d1aae2b742ab8181057a0e64570801d1e8622ec7268e8d1de63c5c12e89230afa11f41438151079a1eec13284a1089a28b40bc8e010ac211d4704817d05b1069650580d503b238044168259079a06940f58c7919fe1724440853306ce0aac70a826e834b2844132839903d631e478b8e6319fe17242e882ab148e069213cc283152509be58882d883b30a0c01984c108a6078434182c902b2141a0bcc24d0cf20eb401d826f0dba1d6a07dcae10066130448a89dd00ee2bb2061cae50e3a028c38d87bb15c20f547318e4f18f233ac0e58cff0a7207ac0438245149e25dc6328ad7029e0cd400585f3057a01445718aaf15ba155c0938d4d0b920aac14383cd0c161eac0c78e8d1de63c5c1cc8edf02563d0c2b5850b1af2030c55b815312e613fc7008b0906de03944a880fa825731e404381cb048a25545278977001617cc15e8d5707322b5c0938c651e2e17241558287079a182c435878d108621ec7428e6f01ca382c27740ab98f2021c67581cb048a07ac5278977001617cc15e8cff15ca0e6476f83d51e2e398c2e482ab050e0f34305886b0f1a210c43d8e851cde11d45428e2b03c9028e028817912f6028c3d78717155e115c53f40a382f225ec0288ae315ae1234557811915ba2a743bf89e9014629ec570801f0a12142c57283ab156e1a2c055817915c62b5c0288aaf15ba27a457083ab12f62a74572848d14f61a2c33880a3003e1dfc0c787971062126408a838703b102ae22b847d0a621cec055893504f207bc387815d039a04aa1c3c04b0dfa28b41c3417982f21c5c3d7805115ae2b8c1a5811515ca11fc3d7805115ae0d2c38b8ae5022a29dc38a8b1508120bb42a1c7490dfa16d223fcae1075611fc176859b106228ac381852189c6101c3a4415790622b943d8852102ae1d241be8a2d09c505e60bc8ae489f3264c1a1836e82f331e40438ceb0396091456b812718ca07ec4bb8955091a002c2f981eb00a23c5c731839902f22b8472783d515c62abc56e8d4d08fe155c6ab8181057a13e46bc86f709fe0a1c13481f301ca182c7378e851d1a21ec2528edf10861e347a1854507d615ac2b444f998f2021c67581cb048a2b5c0938c6503f625dc00585f300a22abc6a68d5715ba155c0c082bd02f22b8423f893b0c8e0f54727839912aa12340f58ef31e2e398c67f83d9124635e414384ff12e60f34072860b1cde3a14746879710f6153c314854906de1cf4433847905b63d0c77e850b076a054c55b8631161213e2297c9dd145a1f44271874889e31cf4493447f95c20a343bc847f11dd12560c7818b00a2195c298825d126a04440f7808d02ce114c34184a9050a1254209417995ae2b8c53b8715162a102402881cf02320b247468c79010e33ac0e58245024e31940fd8977001617cc5578d4d1aae2b742ab8181057a380412c864703d6398c67f83d90b92248c6bc8e0912ce09a40f984f102f213ec73786110c7e21ec2a7852e891b2b5c0288aaf15ba123421d849c891b2b5c028811915ca150c3d7834b01aa127453b8b150e2a10240f787490dfa20b4246454380a22b5c5728543039e12722a1cad7093a2b5c571805102322b9453b8715162a10243238aaf1a9a2b742ab8c6503ae009c2f782451472002c2f98ceb12aa07ac0938c7903f6355c19a82bd1cc63b7c67f83d90b92248c1438d7912ce382c13481f30a8638041b784fb1cde184c31f82bb1d1a14be69b852e893b1eac570449984ba165c32a873b14ca16a44ee849d09310d2e12e834a89d31ebc028864709d20d2a2b4c55d08a61b644e184d308da094c49444cb80761ec404684ca839f29dc58a87150812157422986d909a6073c0e487008abb02345058b1b039e1d222a4c4c100760b744ee8ac5104a2d2c49042fb93ba1d2437e82fa8593191c56b83ad007613043f889dd00960b222a1cad7075a130401d88e700962c5a1d9c25d163d070e1d98e0a81872b941f5854515c2148c26083b7051e2774061887703860352297cceb1e2e2b746a6855708760ad451345198cfa1a1c32b450d8af219cc2aa84b08a0714cc28744ff8566382a0b1c163114513ee700836f09e20aba27cc9030bb913d6481896289df172410a44e984ba0f62273c24516620c6a272c967120513761e684750c1e21ac39244db8e0e13ba26cc00d0fad030e41d80c2888f13843ee8ad7159e0bb45998447006a097432a86388997199417543af95c60eb41f183ae8447024c02886fd0952088c13c44bb8102191a0cccc650b7a2b5c5248198897319742548a10847b) (ReplayFast.packedGroup 6 0x196c4bd8a7705d22a3454a88e90f76163c41686a5097a098c488806d0c0e214c04988eb083a0da41ac40ad95ba10ec5708a9d0f9a2b5c5b585d3001228ec55d8005015a064432a871b0d1e193400f80df0cea10944d58a71091102b651d897b015a02c60c78560815b04ec57240898ce21a3201fc0a3007e15ea036c7bb113500fe01f8ae480ab193444d86970ca900fe63281d719d6022c12281eb15c62b5c0518f171cc600fc5708e4f07aa02c40378e1519fe16f4527897701c2028c05885d50aa62b5c01f8ae315c20eac3998051031e0154203862504ca15440fb864707b2097432a89a50e5e1a34210818700621b64105816e80ab063c0eb8ceb011609140f580a3016201bc67f85bd149e25dc70a803f15c20f547278ae300a2398c044824d1af203640ca8a73050e20f41e685030c1639bc742806d031e2b841cc8f1700c2148c7a18e8d10f6129402a406d9c0214cc7048e1d14d61cf415184a500da1a4c1ff406d8d262b841cc8f1707ea01b40a640898aa62b5c57083ab0e6601444d280ad084201dc416808902c61cbc14f855111be1044207827081c30644070818b031214646bc8c8f14e605ec7008533129e3b7c220860b02fa143c4c489870c4a39bc3ed86571d0a353c14d8469057617240828e09113e240c0d2417d9dbe2b5c0c8817107560e6478b85610dfa12a41b382571cde3a34742887b10d6210c3c68f430e320fac0be40e195c20eac39980e1080e154417d872e834b3a34513417d875214920bdcad707560a0c196415592060b6c2ee8efd0c620ed20a6cf4300a902c6571803f01462b740aa80a315ba1f342ab81d719d6022c122805b1a9a2b5c571803f15c20eac1ea8e4f0732002c2f981eb00a23c5c731818f0e3a33fc2de8a4f1aae0cd415e882d0162075c675808b048a016c00585f319fe16f40f58d4d149e355c19a82bd031e2b7401f8ae107aa393c5718ad700a2398c1588d37050e29241e6860b00c60182058ce0104b20f3430580b1029a18941328edf0c3a02b44898d3714b63a345248f4310d60aac1d1878c82ab055434989b882ab2b5c0c88add01c226244c387da82a32b5c141803b05ce114a070cae107561ccc4d28421094228b44ee872f0f022bb414f84f300ee237c200803108221922056c9a515c20eac1ba839f03c605744ee87dd030e0f6407084bf09be02b20a6c0891c022b841ea8e4f03d63c5c73185231e8634dc7468a490556382423a8e6f1d0a11e439e836f042902c656b86930ca902264d2873301321e04323815d02a21f72031cae10a463d0c2ab8e4f1e2e398c7468d790686259c705899301ca1cf47378a5f08f1018656b84c113ba2b84147828307561e04377803902b22bf201fc0a3029a05542ea803f117609940b8882d0d2612e201fc0a302aa05342ea803f0d2605c432b865d0d2e12a444d82650ac100fe0aa855302e22c5430d85510146175456b814d03222b8c17d872f011220b401f882d0aa605c458a861b0baa1f3456182651632206425085610d4a1c6451486fd095215f429280b104ae1ea42378af104020e2201fc03f0c9a189458c85610e321bf425480b104ae0db41ac403f81462b5c0c88a7715c6014432e84b903aa01840318265007e181c1498745060e0eac20e4179853e11c4230415581462b740a687cd0d2611f20a6c14d0d26028a0a6ca770e3a1c6c3dd8715162a10240c78ad7014601440a68add02e20554126865507ea1fe434b8647113602243f0826510b22afa0aac0a30e3a1c6c3dd815504ca1a6444d4155829a2b740c7871d0e361eec53b8715162a102456b882d02e20c7c0b1872f02f2028c38e871b0f761a4c3508699113629dc085847d02aa098c13286eb0d4e0ba20bcc7e11019058e4f781e302ba05460dc877c829b29dc38e871b0f761c5458a818f15ae028c3e68ac30caa098c4d286eb0552100453c413b95ae0eb401d84c100ad04ae1f6832881872b8456b89a513ba0c7401d83b7131e208402b8781027623ec14f84110801028e051897b0c8a028c0288ad715c62abc56e843b15c20eac59d80c3157104565578add08762b841d58b3b1571030e56b8aaf15ba10ec57083ab031e0e6c57280ab95ae2abc56e8a9d12f629ec21d8ae10f2e3a346a681190132191c055843b15c20f547318e4f18f2021c67581cb048a07ac4aa8a4f12ee155c6ab8181001617cc15e8ad7024e319467f85c905560a1c1e6860b1c0211d47378e8510f612947048f17073235e44b9836f0e7a219c16d862b1dbe3b9c3c98eff1e860c8406e844709e902ae57084c100660a3c16283790dde2a82051cae5014601445718ad7155e2b740558e8d03d631e40438c65004e17bc122805b0f5e0d2c06a871705d6002c2ab8d4d0bea046478b8e6301861ebc38b805105d6023408c82830066130413c84530d06056428384e881873804515882d0bf6284c2718a15080e296c52a87491e86088c67f895b0a6607bc2578907000a293c35f8d570d7a0cd472781e481572b940bc83d501863a3463c8087001633ac0e582450be607ac57180a300a2398c56b8c6512aa049c55783ab0f2e293c56e8d4d00b62cec2ab8d57066a0af405580a315c62b5c0bc83ab16761e5c49d80c300a2234c45d88d1119a06940b1826f0a6224d4210865d022a0444095840704ca053442e8863145a))) (q (q (ReplayFast.packedGroup 6 0xeac0eb8ceb0116091402d8d7914e602e40f583d51c9e38542ab8d4d1e2e398c2608283051e34dc6a086f719fe0a1c41e85030b7a0f347378a490c163a144b38e0b13261cf4061824d08be3a344ee806308f21e0403086ef1e86010419c81e08187130457081510185055e01e81570af5058645d8ac282af00f453b8add000a055c22f89b90f521ecc31288fb05d22a4454c882d0d4a026c25e838912a6222c33f8a43104d055e572803d15ba041653b87cd15ae001441680fb020a22dc15b803f08fa189434a867f11f60ba435287051522026c1c484bd111616241548354820b29dc38d871d0f762b0c38a826304ca08c40c940fb905a29dc3e6800501f622dc0c882b7007e11f429786250d2a19fc39788fb05d21a943828a9101360e2425e888b06e6162207dca770e361c743dd8ac3162a1c5413182651362064c17482a90d4e2be408483d88147246453b8715162a073c2048043020900f657283991dbe2b5c48c8e1515ba155c6a68c6503ae002c2fa80270bde091402d80a31c0217ec2998605105a3c5c7318d7914e6253c4ce80fb0f5e1c5c1a58a2b0c8a035467f84e3080e00f207dc0a30a66385456e85571a9a31940eb800b0bea2b5c0138c790bde091402d8e010bf618146bc8a73129e267457283991dbe049c7798f171cc633ac0fd86f71c12387453582af1cde184431f82bb1d1a286448189671a6e08aa01ec9070e923a341a08af50dee15147048f43007903a6705843e81472b5c57180e918ca075c01385ef048a016c70a8f171cc635e453980a315c2393c1ea8ae51dbe0e6469b8d410dee0a1c41e8503079a39bc3058e850576055c07d8ae107aa398c7278c6503ae2b5c01385ef048a016c53980e91a6e350437b8287079a182c70a883d0a0639bc74282bb05060e6456e85571a9a3c5c67581eb08a625541f084ff13263d0c39e8a7c82af2b941cc8edf15ae2b8448c8f17002e03ee3d78717069603542698e8d160621ec421878d1e862ccc1f08156802f2b941418ad701f6005c02182c90a5a0182051cad71af22b8c48c8add014605843d7834b01aa19142038ae5033e06840ce80e70a0e1d7c081416195ca0e6476f8a7718ca075c56b802718f217bc122805b14e62b8c48c83ad01d2049c70a8add0aae353478b8e6319d607640c781fb011a34dc09e86f704560a1c41e89671c16264c0f98e1d055e39bc308863f0576058400e8e8d1e862a020b0ca7712321c5458a81cf087204160e88104827b2b5c06a81210765028e53b8c6503ae2b5c01385ef048a016c6bc8a7315c624641d680e91c2a3c5c7318ae51dbe0e6405187af0e2e0d2c06a8cff120e0d0437b8287107a3a343228407027a2b942a1413d92b607bc299829f081226742a2860b1e8621ac3c6859b108621ec7428e6f05ba04f428740a395ca0e6476f8c6503ae2b5c0138c790bde091402d8a731232049c70a8add0aae35347318ceb03f634dc29986f7014608ac302883d0a8a259c4ce8f431c16264c070413d904a3932082c74903dd0386746826a814700cc164829f08e2297446f406d8a660a2201fc7a90a0900f6544826a800b028c2bd8ad700da2b843cb80a315ae2b8c01f897b00da28ec42d8ae5000a20b422a89dd15c23a3425180a315ae2b8c01f803d12f601b451d885b15ca0014416845513ba2b8476f85330ba60f547278c6503ae002c675808b048a17cc70081eb19fe16f452789770bf63c5c7318e150c0a0f34305886b01b2005c4d2813d1af2065469b8a731c1211d470e8e6f14d63a1439e887b10ce210c7738eff0f2618bc06e83210c6219542ee84690502240a06ccae107560f547278a4f1e2e398c545878104823d0c2968d37135607046a782511492253c15585031c1239bc70e8e8514d602b643d80e0800b20b422a89dd15c20eac3998a3b0ba6014456e87cd153a08b455d80050ce21cbc32a868f0f2e0be41f3406d807e25ec53b82e9151a2a5421d8add11d2028c2ea8b6b147620b41368561020e217c48886a304c622c400e8a2900da196c35683810126058425e864b0b1100f601e8ae480ab0b0c57083ad09821ccc4ee828f0bcd00f656b805115c60364335803f1476028c2e9803d1af231940eb8ceb0116091469b871314e603a40f5819119fe16f46a08b0704960a1c02a8e4f079a398c57083d50c161c6c126845f015a0eb478b84c10e662774147882d0a66215c76f82e30622274470a88d9040620f415488130a06098c4588e6f03ee19541ff8e8508d21a1c6a782bb0332323c705899305121cf42ee82a305ae210c77387931e861d1c437887c81b300fc51d80a30ba62b5c01e8d7903ae33ac04582451a6e1c4c53980e903d6064467f85bd1a822c1c125828700aa393c1e68e6315c20f543058ae30e360934056805110620b0c4888e8d1c2a20f42818e6f1d0a21ec2528105106235e456b803b1c12382c54282dd11b203644098d4f029b22c41ff41059c3a2b947468f171cc602242998edf1e8629ac070c84309e21e4a06ccceb0b7a07ac56b8a4912ce2b1412040898e8e0f8a02ac0a315ae00f40c8871d0e3600fc3dd805504da098a01ec03f12f600f403aca3b0ac100f60288ae3031e03645728ae115ae00ec1d68991134a00f44c7808900ea1e043358411052e0b9206ccae3007e028c056871b0e3a00fc21480a3003e) (ReplayFast.packedGroup 6 0x2b940088553043220b451585210c8900c65728ceb0fb2002c04582450be62b5c570807115c629dc008855304aa024474680811a9e25b433b87a11a6e35046ab80a3003a22e445d893d0b5e10e40328f4304c6191c0c880bf080e027418284a1007a01f402e8aff08a600c4473403d8fa6039c55981ef1c0206044ee8a290bf6117c3d48d791c9a2b8473187d3156624ac41685610d4a02ac01e40bf82e202fc09082ed00ea1b240ae84bf0762166407b8432817f047402186c903de0d240e882fa814700445708071010234dc7468ae315ae0e640f58ceb1cc62c542a8809b014502ae51e84508137095404887a10e32026c03a80490239028e3ec808b048a25b46bc8a7305aa353c7268ae11c2a3c5c7a18edf19fe16f4524829b050e20f401e83cd0a0639dc73c80f112661aa41ae409b8122154c1ca808d854a1f92040c0110122154c002808111720d4c154816104c61f3453b80990afa11f41748695105a026c4454081962a058404c831f0102062c082408195c62b5c38c80110e8e02442d7893d0aa605c43308a6f13ee020403a811d00861b2409680fa80eb154c0b8861b0aa20bb455284df0e9101c67468ceb0fb2002c63c81cb048a17cc008809104aa0e640f58e4d15c2154c0b88e151e2e2b5c6328955024e2abc08b84d3068201244bb804b003a22e445d87ed1e86098c0f1815d030e34dc1218335057a01d44b08071041e353c6bc822b0536259c143883d1c16264c1e6850301e23b7a038c09102a601c457f40758192031c32481bb00ab0c14096404b84aa134c04881170aa605c458a80a30aa2186c1a4804b1636137c25f81870476198a00bc3ef11650046008801715ca1c5c1de8ad7009e1ebc1a58111011a0a9c38b884515c6013c27081d502ce05b4176804d0df21a0c05f81c480232b94008897b00ea004456e8e8d08762b841ea8e631c9e33ac3ec808b048a016c2ab8d4d03d62b5c00b8cff0b7a293c6ab8181001617d415e8d790dee0a1c1e6860b15c63c5c0c780551c0211d47048e6f1d0a21ec25280c315ba004421d8ad7031e2a7405587cd003e19540ab40c39e863b7c42187931dce219c39e811881572b74008843b15c22b5c00b8ae3009e1eac055818f0229018e1f58526802300445724041854e297402784e1001a097c201811b0df213540798a1f05fe0354185830d04a62cbc19b401195ba005c56b801115c6010472780c31e860f5467587d90116091402d8d7914e602e40f585571a9a398c67f85bd149e1bdc14384ff079a03943058e6f1d0a018c39e80df02330dbc15940418186010453b893b009e0a9c270802511f61e5c20382f30e922b1c41240c3809e0a9c270800d07d615142db8a5d1276230401a8ac505e61d4432f81e080232b5c008801715c22b8c7268add018601060b080990081030e56e801715ae049c7a1839919d61f64632808b048a016c6bc8a73017207ac6a68f1718f212ac37b8287079a3a341a18e011c1209a476f81bf19fe25ca04cc989130e2b4a020c04d14ee0a9c27088fb063e22ac52e89b51172059c0b686f911be1a0c13188c1038a108c0c88302804b013c08c804d054e13844558a5d02ce05b437c88df0d06230401281c50846134c4d88419039206da008c01715c60a9c270800d07d615142db8527136a26c450f889d006a151438c804d054e138452e825f158a1be418580110d82106421182490361005e00b8041147625ec41688ac80832b9456e801708762b84020801f15ae235404c87cd13722b8c32a89dd07562694545409995ba005c21d8ae10082007c56b8a9d12f6236c04c88d515c60eac399882d08aa277439780c31515055e570897b11aa236c4ee89a50f020eac57140c38caa097406a404195ba005c572843b15c23a3476f8f4319d61f64045824500b635e453980b903d60f547278e151e2e398c67f85bd149e1bdc143883d0a060f34737860b1d0a21ac43d88430f263b9c433873d011616f452786f715ba155c6a684ff132500f657283991dbe385478b8287107a140c1e68a82802f00f42bd81d719d6022c122805b03d6055c57083d51c9e2b7401e87cd1c2a398c6bc80b914e62b8c0208989130e18943ed826307fe26e467f861d0b7a293c37b8287107a140c1e68e6f0c163a140618ae115ae0eac5728733002d030e70085331c123874535873d00c63d0c52d8a570186190a020c15715c22b740eb8ceb0116091402d8d7914e602e40f583d51c9e3bcc70a85571a9a3c5c73180411dba33fc2de8a4f0dee0a1c41e8503079a39bc3058e850576058c0ab8ae107aa398c72781d719d6022c122805b1af229cc05c81eb15ba010467f85bd149e1bdc14383cd0c163b7470a883d0a0639bc74282bb15ae3bcc2ab8d4d1e2e00ec69b8e8d149221ec4b388431c16264c77e873d0c5e219c23c8ee71e863be478885e3072609cc52285e11e163c14783848516062ccc16e84ea82c738042998e091c3a3a34535887b0e7a210c4338efd0c5e0ed431885dd02ab240c15940c38e72167a020c1d719d6022c122805b1af229cc0f5815715c20f547278ef31c2a2b742ab8d4d1e2e398c1cc80411c0214cc4a7844119fe143c30585bd1cde293c74286f71c123874535873d054612943148d371d1a2924433896702a9018e78b80619d1a11e2020cad702ae2b8456e803d15c6)) (q (ReplayFast.packedGroup 6 0x474126815f008610840f7852500aa08d437e81d104c60ddc0dc81a70b1500f60028ae707d600ec0b884c10e8e152c12a809115c60a0c13c8835041216cc225823300fa14b43bd85a30b4a057c12689a90c92031c56b403b807a00ec036c717147616d201dc03b19d601b400281eb07aa398c2998e151af2353456e85570fb2002c2fa8e01071a1814045824500b629cc4a7899d0c163b7c7a28d371a821bdc7048e1d14d60abc7378e8505763b7c5728d790aae3c5c7318e8d10f6210c04e40a39dbe2b946bc8f171cc602763c98cff1dce16f44338a4909ca1b9201dcae500da2b5c577800515ce0a3c29184c100762c0c16e84eb0649023e4d287311016256c523864713ba225c3468a2d05e101b67318e4d19d61f640458d790172091402d8a7300da380412c83cd1c2a253c299850f1cde184476f81eb000a2b742ab8d4d1e8a3c5c67f85bd149e1bdc7048e1d14d6395c31f82bb1d1a08840aa406d905a39340368e8d1dbe398c67587d90116091402d8d7914e602e456b8ae51a6e350437b8287079a00e4737861110d6130401d8ae103d600f451d8add0aae353470a80051e8a3c5c1d08cff0b7a29244b380e91cae18fc735887b10861e4c77388671d021cc440586470102063c046ca1112fa1f6a036ce8d1dbe398c67587d90116091402d8d7914e602e469b8d410dee0a1c1e680391cde1844435800515ba155c6a68f451e2e31e403640819cee39e449989dd0fe21fbc4ad8003100d01b667f81eb19d6385456b8c65024e25cc69b80e91cae01b4110405d8f5e05140a5875c807b2b7401e8229007a28ac38b87af000a2b9457383eb0a8a019c4168ad7123215f4271825d0e920172035cae509822bbc276406184ba017606a81ee807b33ac3ec808b048a016c6a68add0aae002c2fa80051c2a3d1478b8e63007a380429985fb0c0a2b9476f83991642139c41e8e09133a387453580e080b31bdc3e0403d95c62b7456b803d000a2b9c2a283ad00762b9403383eb09820a0c02e87cd03222c7c035813b0c92114c0ae8aad03de11244bf814100b204fc2b8841f084e14f40fa80d708ed017614184c115ae0eb448c813d03de27743a4845303a2157201ecf17000a2b746a6855719d600f402e87d90116091402d81eb19fe16f45278d5703023854700894f001617d415e81830a6626746bc8e8d07aa398c30585331c02022c0f585bd149e355c70a8f451256382470e8a6b055e39bc74284790dca055202ecae315ae00f41d5818f000a2b9c2a28ae507b60fac38c828f0982148c2b88965114e04e429d80db12be1ec43b680a4807b393467587d90116091402d8d4d15ba155c00585f503d633fc2de8a4f1aae060415e80051c2a3d1478b8e8d15ca3b7c1cc8d37149235e40ca8967050e00e407481b48073385441e85028063013415087470cc22b22008c9b513650016002894100210016018897b0c8a2b94018882d08aa00442a9803112220014008897b14762b5c01e8a290d4a217c46a89dd15c20864004805d00620014008897b14762b5c01e8ae31dbe2b843528911145223544ee82191d1a0f547318e4f1c2a14cc67587d90016022c12285f303d633fc2de8a4f12ee00e470085fb0c0a0f34305886b00123c5c4498897062e03640f380350fde1fc46bc8195091629cc41e85031c1214747378e1d0cb63a1453583210159017618a888912a60aa4409835b100a1e2c4588659006a269432a87cb0d5a14740ba8404807323544ee83ab109a222402e82a9011e201401c815903f9017644489fc807b00c451d897b016200c446a8ad713ba20b4018897b14ee0ba45468a95002223a40028911020e007c10c865b0d4a28a41c08af312a60c52018c03d0af600c4008855300ba004c00c892080bb004402e882d15ca020401e8ad7032200c457183ab0aa601c40c5818900c21bf418982fd082a07bc01a82e5011901864168ad700ba2b9401e8191002202040388189031600c457183ab0aa605c403084070e02119c33782e480c301844168ad700ba2b9401e8191002202040388d790312062c1cc8edf00622b8c1d58ceb0a66380470a8f171cc6158467f80cd088216f4539894f0256114c1728195006a38240f787df1c3a1d245358b1d01c102062a9817102f2154437e84070ac101c6297872e80c300f42bd803d00622b8c02e807100220182038c3a715ae00ec0c8806a80c301c4572806080e3064456b803b15ca054434640618c8e2cdc2a9817102f2154c32381c70aa20d5c1f7808f0ece1a0a02ecae5002200c402e403d806200442a9817104aa00f438b8ae5127612dc416842114561914271840708cd017604885af0cb2154c3f2825502e2063c1ec81dd0086137c267844f087a24840ae8187046a086c29584bf086500f663c808719d6072c12281eb0022024401883d50aa6385478b8e6315ae31944aa8127149e25dc01e8e4f15c60eac3d28aaf0fca086459d85af06ca017456b8255031e059426f84cf089e198c07c841480bb01742848f4319fe35e4029814f14e6092c69b8287107a0a041e685031c16264c3058e6f0e7a3a14030405d95ca015629781d10e9100f656b801101220954018855302e200f445c88bb15c6098c1d58aaf043216bc59d832706462b9448f852f09a6015201ecae515ae00440254031806215ec018871715ae) (ReplayFast.packedGroup 6 0x1c6c01f8191056e0f4404780570c163934435850f1cde3a1443d862710ce3a047358e571326382402c40478d4e222a010c0050a6635e456e85571a9a33ac3ec800b0bea38041c68c790396091402d8a7304b22b5c016807d003229dc3ab8e15129e267448c81271de607ac7318ae51dbe0e6401084b5031a05a41f4891909ae151438c825f15ea0ab41e58043041a0de40ac814280433d0c04680ad1d1a1eac3058e4d18ca21ac28784ab1cde1bdc7428e0910f6264c72b804680332b8c00c800515ae008200cc00515c62b5c00c8ae10e9d0066016801915ba058453b800515c615b42b98e8d1af233ac3ec85cf0172091402d8a731c0209643e68a411e8601f4779818d15ae398c248849f0132006c4d6831f11f6276457284090e360e640b4803f03220adc0ff872f136a3854299882d07a2253c4ce860b00ae39342878e6f1d0a21ec3e084a50dee38244c98e571cd602c202bc3ab11a223344a280568033001456b8019004b2b8c010c2c70d1100665728d7919d61f6463c81cb0172091402d8a731c02096456b8ae3000a2d443cb8e4d079a00b45708a770a6624642b685731d1a049c5208f4300fa3bcc73183990032063441683e914ee135c153804f004a18ec20b88fb0e2a28344ff898903d2008435d40199c2a253c2878e6f0c22023463281fb0dee38244c980191cae21ec73580ad094a02c674088670c4e3b7a056c82d031a05a473c808f0836231c12681a2811b06340b483e90e2a1cd409a8af504ba23844d2407d811a01f405640ab83222692046c07d15c22b5c0028ae316a20e7203ec02d08762b72016c07d005a025203ec0ab15ae01f404640ab8156023456b8005072d02ae04680ab015b2b8433640ab800a02341a2802d0a5a1ebc56e855900ba157c4168a2b0985028e48383d6812701743d784c3026e05243068777100e1e3c394838e805b2b9c002802d09ae08e4571402d811a00b457280050ec62b8c040cae70d5625aa016cae51c022b9c0468005031a024c5908e0919d61f6456e85570116139c1348993003235e40058d4d0bea0e3470a85330c0a1e0c72683cd01462b84746887b094a398c72b8e6b07f6151425a8399105a3d1456b8edf108618ac0408ae7011a00141fd853515c62b5c3b182d105a61c6426b895908f600b41d2844481033bcc2048efd1e1e17a426486c51dce219c7408731011e191c5828080812702340028758811b00145738a4080bf014419d4047944a189a020c91906d603141b883c3040a19ea01ece570386264a01dc719096a15d40c6895904ee246c24d825f115e0de40ac89e312f100b60b6845b08ba29740f04007892e1e82002c03b007a2b5c0028add00de2b92002c007007600145728ae715c608a42a289b509c2018c21088ab0082134c16781c9005900f60368007800e250401d40199cc602aa003cae5000a2b9c00c854500760a9c2708add007a1f341f58063115610ac31d817315c61dbc0468353143e024c1e4877b00be079c236857115ae04e401a804701a22bc412489a50392001a02fc4f700be1362055c63f00fe39ba051ce630c22182c73783d51c9a11d204ec2b907ad01fe14a84c5055d006e086810f072100665728019031e00f456e89b90c9a193c2474019807600f40028ae7013a042c2a282a706a5004e00d801900262b5c03f409d800a2b9c01d8ae3013a2b5c0278b250e320cca04ec57108c5026e270813100c50236573856b0a3e10b201ec03b10ca33ac3ec8c790396091402d8d7914e602e40f58955149e1bdc1438ad7068638047048269133a3a340f58ceb18f2072c4aa8a4f0dee1f64122805b14e6380470482691dbe2b9456b812718ca2b742ab8d4d000a3d1478b8e631a6e29244b384f909f639bc308863f10d621ec42187931dce219c15a86e4807700f438b882d1456276c01e8005013600ec38b87af116e2b9c56b8645080e28ac416871709c61494048808d15c5026e01e8095007600f4002807582e228ac416871715ce152c32284e3080e1c040758074812b1c5c04a408d8ae215ac551407d95ce2abc12a80910b32012408b893d019603ac4148402807b00f457240758122158a01ecad7007a2b8c0028ae7075600ec3a3854b01222a1c3f284390182078405a859a80ab358c6b288f30f2a214201ec03d1dbe393470a85331af2380467587d90016022c12285f3071a18141e68ae103d600ec0028f451cc633fc2de8a4f12ee29cc4a7850f1cde184469b819500fa398c7268e15007a14cc6bc8e0119d61f64005808b048a17cc1c68605079a07ac02a882d15c22b8c03a8cff0b7a293c4bb8a73129e143c73786111dbe0e84746886b147602340c78ad7000a3d1478b81951c1238745358e570c7e39ac43d88430f263b9c4338e810e62202c0478647049a2c140a6808112fa216a03ece091a9e38745358e570c7e39ac15d8e8d1dbe3c5c43d88430f26028c77388f312c221a203aca3b15ae0014573882d0076152c557821904aa024442a80510092045c5258889024622640f18ae7101a152c3f283eb08e6061c49e845901ea03ac3848b2e80ab0014573803b15c62b5c1f5809b000a2b9c01d8ae315ae152c033882d01820014573854b07d605c430d80670e321d1c048880d127a1f1433080eb03ee20a4367833f13ee15c403e86470a5a1dec03a85a50b46)))) (q (q (ReplayFast.packedGroup 6 0x264c05884691cae183c15a8318817f0fac2888755094e2ae2002c957045e2b745538004811b28ec38b87bf0ffe16d44e589c505821732032cae115c60eac015800115c6020c02b8e0115c207ac63281d70016009c2f782450be6049c63c8ae5073228ec299882d1c2a393c7468edf15ba353402d85570bf618141e6849d0aea3c5c6bc84ab0dee29cc01c8e091326395c7388a5f0c2621ec15d88430c56032438b8ceb19fe02342b3822110ce3d141908ee71222019440f8eff1452288430180bf01b903266bc8f170aae049c29985b5157233ac7a28221019102fe69b843481072b8c24e857515c2020c06880a18a8e2b943a38ab107d620b429183ab00262a1c06780a100021f3431180ca814327c412a817115ca02fc050879d03361bf402188f907b20a1422940d1875600aa067c9f104aa063c1ec80bf00861e72015ca8715ca1d1c55883eb0a4602fc3ce86b9005502fe572815d0aca11cc21781e08107393c2998e1503ae2b8c24e8d7915ba020c2bd85cf017218141e6824500b629cc000862312ae1f342ab8d4d0aea3c5c5708ab11de620b41d5801313e2032c0c780bf153e28fc40086fd019b1bcc26d40bf99d633fc2de8d7915ca0e647278ae11d1a3b7c7a28195007202fc051c0a30dcd032e5588ae507d6148c0c889350f3a2bdc2108167030e28b43bd84e305ea119a041cadd0aae353463281d715c612746bc85751e2e07ac57283991de614cc70a8ae11c9e3a3476f8c79004e014c0938a6d0c0a091425583cd00b6011c37b80390196393c63281d703d6009c536824500b6049c56e8c7915c6127425580471af21bdc01c85331c2a014c30283cd0aae35342ba8f1715ca0e64779882d15c20eac7468edf0f5e1c5c5158cff120e020c4c98e571ce2297c0d4861310f60aec7a288430c521c7c77e8f0f0bc60e4c1398a450bc21b1477388670ace34dc52489671206130457285010662057c46e40cb99d6255405f89931cae39c452f861310f60aec42186291dfa3c3c2f1839304e629142f086c51dce219c2b380c999fe023200ac3ab0029020e705808312cd015e5728ae10a4613041f0828f00ae085a063c34f054a198427e40c583d6293c15840c38fba02b600983ab0c8e0bb405680c18a760782050c1d50962010c08480a10f3902fe0f584fe816b0bdc2cd409795c2148c009879709c20bdc17986b908420a440b3816d012e2c2200ac0150f3902c63d487b30c0502b60c4816d1001029e45887a68147264c72b408f8a82096c0ad408d98ca385425640839a6e028a038ca07141e01c203ecef31c022b941cc8add0aae35347a28edf149e1bdc70489931cae39c4742887b10863bf478785e909921b147738867028e0552038c8831022098a032c7cf0e21015e1b08ae4808f2b746a68557060100fe700801d803a2c82016cae50732385476f8f451c9a00e407882b301d1002676f8ae51e8a39647388e8510f6210c3c98ee710ce051c004401d8a6638544a7899d1de62b941cc8edf1e8a38244c9807f078a153426e80098f063932003cadd01aa024400340058f9a08b2000c0050ce6002400080050aa61c3400e8ad715ca0614008402582e2135c2a984b10e1a0ff43b182d3004900767468edf1cc633ac3ec800515ae000400483fd15ca2b8c69b82471af200b42a983e90e1a00442e780a700de3854299860511c60aa441687871c9a0f343898a73031a1024555801d072e0064737861110d61d8c1698e010dd635041cc8ef3004a3d0c01f88bb04c60644038808f137a3a1443d862710ce3a047358e5713263824583892a807f00042a98009000a0fa447182a9005a1bac4168a770812063456b831f0e6a21e431281910cba1f6c03881bd0f420192012c3e9031a05c4330875502d612ec2ff401d95c626dc2b9855307d21c342b6846f02e2186c0c6824f115e14da008c25509a5002600487bf005900265728009000a2b5c5554009800a2b5c0c68169096a0fa40008171005a29dc00e802d000a2b5c0c683e9000205c42a98a410b0e0fe445c802504c606444d28009054e0044235401d8ec625ec41882e9139e011c571849305a20b4c004866102d6007c00e86f103ee00fa023c0010aa62b5c10c402f8fb20d8c045400987f209b40048a77105a28ec4bd897504c62a3445b8a350f521ecc25e83c10702254c18a822f0baa10a42fc802f0d6216c201fca7712f60ba4546865b04da002413188b708fa28d43d986ad097a0e044a9831511b208bc2ea8687035607b42d881f0804b09540488ae31496045c0c6816912b208641d880d3019e14fc346400180022b8a00cce011c2a14cc0764001800a00045708ad70e9d005e1d88749002e0ab44bc40018002001456b80248003001457284b515ba0fa40008ad7145620b44ac83bb0125000600c800515ae0e5c0008ae2804333fc69b832a800300045708ad700321eaa000cd7915ba155c6a68ceb0fb2002c2fa8e01071a00b401085cf048a016c539825900322b5c53b8161013220b447d82e900361f3403e8ef3000a06347318ae51dbe0fa41cc84b50812124c7468e150a66253c4ce8057000a2b941f48019096a124c56e802d00422b5c0c6807d14ee058404c88fb08121d8c41682e900361f34000826303da00fc0c8847d056e07e41e880710c82020c3498695008d015e7a1831f13b2) (q (ReplayFast.packedGroup 6 0x38c43840098012144c69b85331c2a005c0048ae318ca014c3028d7918f2021c2ba8011105a04cc67581cb048a049c0fd897714e60004572800502ee007c700894f133a25540f5881714761f1c7a282550a9a3a3476f83f71c12264c03f860f10d600c401d8ae307560024015403b81220c3c2e588ff11ea211c42083dd0b2100c67008c79105a04cc67581cb024e31940fd8ae31af207ac4aa83f71c12021c122897714e638544a7899300fe3c5c1d08ae50e8e28ec7468a1b13b6121c20381f719fe0a044818e591ce2088472683ab0a462ac4067401f875a02242cd401795ca0024008800500021f1c00b8c6515ca00243a38011075e001400087c70a9a3b7c78b801f19d6255469b8ae31af207ac7a280310f4a3932018ce8d0a6638547008c79010e002c01385ef048a17cc1c68605024e33ac0fd897714e6253c4ce80190c1e21ac1fb8e091326395c7388e8510f6210c3c98ee710ce051c4818cff0501007e008806c802f2b8c04082768023002412a8ae507d6151c0088045046e0152008cae515c600241f5854702e2186c38c80110ae2007a008c00915ca000400b8005002222d4025401780122b9411e8e0115c635e42998e1507d631e4043800b00023a3400b8d371e2e091c2f9838d0c0a00c457283eb00122b8c00b8074806333ac01f81cb1671007e0488551043a2c6c552818680232b9441683eb0e2e28ac27180110a49005e566876305a203aa004cedf1d1a353463c808700162b742ab85f50082380401d8ceb0396091402d85fb001235e45398259024e07ac03086f71c1209a40f98001000a15345728ae3002e1f1c03d860f10d60b3478b8f4518ca00c41b7806515c620b4009801e80cb393472b8e71044234dc15a40319af22b742ab8d4d00d100266a68c79010e002c56e85570bea0104700803b19d6072c122805b0bf607ac0028001002e1f1c7a281270a9a3a345718edf1c2a14cc30280090aea3c5c6bc806114e61bdc4a78e09133a264c03f860f10d6319403289031cb239c41108e4d000a2b7400b8ae3001215d46328edf1d1a14cc6a68c79010e002c2ab85f50082380401d8ceb0396091402d85fb1c2a18146bc8a73129e2674000854d024e07ac03086f71c12264c03f860f10d63c5c3e38f4515ca00c44818c6500c900c672c8e7114be21ec42187931dce219c7408d370119002601d80170062353463c808700162b742ab85f50082380401d8ceb0396091402d85fb0a66385430281eb000a000400b87c70a9a3a3476f8f1718ca255418d80c5129e38244ce899300fe183c4358add0aae35340938c791d1a00244818cff09dd00c600280010f8e00c4572403b802e0104515800515c62b9441683eb070a04cc25a882d14562b742af8092802f2b8c57280170ad615c401d84e11232018c2108083025d00ee69b8ae515c63bcc1cc8edf1d1a14cc0208e011a9a31e4043800b15ba155c2fa80171af20e3401d85cf048a016c53982591c2a253c4ce8001000a15340938ceb03d6018437b8e09132601fc307886b0c5215d478b805712ce240c72c8e711d0a21ec4218c651dfa3c3c2f1839304e629142f086c51dce219c740808d99fe1342041c30b0d7101ee7008e0904d207ac6bc8add0aae353463c84fb00d3259c69b805680c30bbc527401780c2246c26b801715c901865728ae30e320184047800d1232026c08040619a6e353463c808700162b742ab85f50082380401d8ceb0396091402d85fb0a66385430287ab1c9a0f345728f1707323bcc00080050a9a3a3476f8d41008e0ac400c8e090c1e264c4358e570c52255473883d71d0a21ec4218efd1e1e178c1c98273148a17843628ee710ce051c481821480ab1384240401795c611ec1f58599123209dc2a283b1025e005a020c001000a2b8c5728055098208f42b8868905c20b7406b86b912322b9438c83eb0826029421081ef0a360a7c15f83c3068e01041028b0d0cc5015e52482ee80ab20b4571803b022604ca01dcae50e2e28ac1f5882d09c624642a287490366019c030403195c60fc44d0803a800b2b8c0028ae515c200c4570800515ca015456e800100ae1f3431186750ef62b8c02684e10e162ac40c380ac80ab00145718ae1105a221402b813315ca015400f406595ba155c6a68d7912ce34dc04e401f95c61e5c16782cb110a013c2708ab1003e28b44ed818f0185007e5588ae507d6148c57183ab08160734176801e80af2b940028ae3012d0156570811f00f621b403487a2803f14ec584400595ca0fac0008083102e28ec4168e4f15c22b8c63281d700ca160407788d919fe224444988951a0e17bc122808d19d607ac02b8ab10b7a293c7008a6912ee00142a38d7914e6006402a871b016215d405f801f12f60e0c488865b14521ab205fcae300022b94570808307d6019440b8a3b105a2364002808d0a8e393c63280571c0222445588a6903ae33fc68385ef048a33ac2de81eb149e25dc6bc8a73003201543a3852307560cfc10480ce816316042918511077e007c54d83830cb6278202acd79000220b451d80050a6638540eb800b19fe341c2f782450be62b94571808d19d616f40f58a4f12ee17ec30283cd102e236444a8957045e015447280ef0b02148c7468edf017e15d478b885f0ac22ae4247897d1e8a065432687db1a6e382445b847d1a9e) (ReplayFast.packedGroup 6 0x3a345718edf18ca009c2f7824506c617cc0068e010a66003c2fd860504a20f3400c86e71cae264c7048d790535003e67f8906801b2b94570828f0066003c0198ae115ca004c21084c1051e10c41d5806b082a14ac294879d001a01dc29d80bb02460494206400d8f620a2a003ca7702e209545728aaf09a61544487890b000e01441a483df0dfa181c2414009800a000c57280010d5e2b84004804504f6285c02780a900aa0fbc584400980062b8c00086af15c20eac4ac800100061abc72785331c2a31e404381eb001a09140048ceb00c225dc00585f31af229cc15e8605079a3d0c7468edf15ca3c5c6328cff19d6393c57083991de6049c63c8275007200f43734009800a095438b882d000628ac271817103aa010c0248ae300021abc57083ab12b21c5c4168a2b09c605c45728645080e004c210863708ce087c109822502a6061c133801505320782002c00315ce000456e8a9f000a1f34311859f001225d44bd844307ca03fc39d88bf04c6029a004c00100062b740028ae7153e188c3e6859f0ef62b940c380090b9a05cc3578ae115c6004c571804d09c22b841d5859b016a0bcc35c81ef08420a34232800f880e1a0c2bb86ee8013000c0028ae507323a3476f882d00022b743578e4f15ce0cbc54f87cd0c321e1470a81d71af206142e780b90c0a0f34122805b14e607ac67589570aae35347a180cd19fe16f452786f7007213fc4c98e5703523c5c3db8a050f59001656e80050006000457186af15c20eac1f98958800b2b941cc8ae318f200040018add0d5e2b841d58e4f1e863a3476f873312b2166c78b800501be3804004804f15ca00043d7871701660d2c175840701aa003a004cceb03d634dc00840058a663854571800100062b743578ae10756256478b859915ca0e647798c79010e393c2ab8d4d1e863a3476f8d7903d600240068ceb048a02e4030805b0c0a011c37b83cd00721b9c0028e5680232b742ab8d4d010e002c2fa81cb048a1c4c2fd8d41008e09641e68d7900ae1bdc4b38e09047d003e1a880548013000c56e8c79010e07ac0068d79000220b457186af15c20eac7278f431d1a1ebc38b8a2b0696138c67f800f031a2b345a884cd002600043578ae115ca0fa44ae81ef04fa0022007ce150a6631e404380b90c0a0f34122805b14e607ac57283991de62b742ab8d4d1dbe3c5c632890706821bdc01c84ff0145003653686b680132b9425a818d00021abc57083e909ae1ebc1a584cd084224541be800f035a06bc17240059326382c034400395c60014004800d000615d400880010c3e05dc131804d105a255c51d8817091e193c2ea855b111d000e006800500021f1c0018ae50a961124104820702862b94001800d0002001400487c7016e0046000861f01de28ec0bf400d95c600442ba800315ca1c64037817107d6151c30d8001000a002430f882d003a003445a850b06be098c07e88b70a4a22f43d487b308de0d3c11384fd08fa093c312820110321a941bf400d80062b945718f4500de14cc70a800d1af233ac3ec800b001200442e782450be6005c700838d0c0a00740178a73129e26742ba8f1707323a3476f8b21003500760018ae500de14cc70a8ae3001a35e467587d90016002400885cf048a17cc00b8e01071a18140008005003e2cc4539894f133a34dc6a08f450aae15d478b83991d1a3b7c583892b003738244c98295014203c200bcae315ca000c3a383ad00f2166a008cae50006003411e8e0119d61f640058ae31a6e091c2f983eb004a3c5c6bc871900de38540b885470c36000400280090c3e14cc008800d19d61f64571800315ca34dc12383eb004a3c5c6bc806f1c2a002400080051d1a007c2e78b31017a0c6c302823d007d00460178a73057a1814008835f04c603f429288bd08de09dc00b8599074a093a00bc17103aa008c06340119d1a0072006c0090129000e00080050012000c56e87cd01fe187c0bb8263116211f2001cae3002e380457283990e3207ac000800915ba155c6a680051d1a3b7c00185750ae208a42e78f171af2075c00f8ceb048a02e47a2805b14e6096402c8e0904d207cc00d84e1009a00340318139002239340df89670041006e00b853315ba2b8c00181d71af2002411485cf01723804122805b14e6096470a894f133a0004002801f1e8a15d478b8ae50732155c6a68e8d1dbe01647048993052a06a472c890312ce08a467581eb004100461d5870b0181000e2a28ae3002e2b941f587190002002456e86230f9a0014416801109c20a9c13087ab166a018c31d8173147e2074482809f0eea1dec0e9800300aa097c00d40118a8a3804572839907d63bcc0f58add0aae3534000854d1d1a3b7c70a80110a6633ac3ec800b0bea00ac4ab8add0f9a187c1978875153e1c7432785d50b720f4c19e402b8f0634dc726824700b617ec045860509ce0f3400c860f10d635e4314807d0109007e30f809910e1004641689570f5e0044515851700ba14b42ac830909861af435d8939127e1b2c39486d10b55006e48d88af0d820924094401795c6002457285451af22b740eb82290b9e091402d8a7300e634dc6a086f7050e0014000861f003621d4675834300ce12cc78b81eb0aae35347468689002e2b9426083ad07d610543ce82dd0d71005e72683cd005a0212008c7170f5e))) (q (q (ReplayFast.packedGroup 4 0x340c684b509ae1fbc45b802903b60fd4028864d00e1002e0038ae100122b8c1d5800502e2079c12a8043006e077c4b781908013075c00580090a66380472781eb0002001c4ab8e1515ca0e64002800315ce3d0c7468edf1af206142e78ceb048a17cc1c68605079a004c203862519fe16f4527897714e600640078e091326395c0d48f17031a2834502865d00be0dec154899a8027393c0048007000606145728ae115c60eac0f583991de63a3476f80010aee00340c681690f0100465718ae107561e04572400f830a0652006c5331c2a38046bc81d7001606142e782450be60e3430283cd19d63d0c78b8cff0b7a293c4bb8a7300321b9c72b8993032a3822004cae115ca0a3c2608ae3000a00041d58009080e10542a8873303dd00265708ae307562b942bb891f0f01001e001800115ce001c4bd83e5088622fc57187c715c20eac41689590f11001e002825515c62b940b88007008a09ec50b84e1165a0134210868308ce0a741088102800f001c090800500860f3a003c00502e209540018ae715ca000400383e909ae0024003878680132b8437688b514ee15542868237098d001e006800900062b9c00088b515ca2c5443c86ed000a001c025400d801200140018f430002393c5708f171c2a07ac0b88ae507323bcc63c80870016) (ReplayFast.packedGroup 2 0x15ec0034005800a2b940378005000e00240018ae7000222d443c831f15ca2c543768555130e002c30f862504c6065c2128001152e2a3c4ab865b116e03f43d983b9070210da005c0010c3e109450288e305521ad2004c00b001200d45708e4f000e00140018e8d03ce07ac000895702e22b941cc8ef31dbe)) (q (ReplayFast.packedGroup 1 0x1c002897b08860f9445f826300121efc416845501550026000800315ce001422188bf12f60f943e38ae115ca15dc004882d0f1211540b480108013) (ReplayFast.packedGroup 0 0x1656b8ae3015d000e57183c680032b6c56c8ad715be2b94000800315ce))))))
private def done : ReplayFast.Store4 × Nat := ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem outputs_ok : [ReplayFast.get4 done.1 0, ReplayFast.get4 done.1 1, ReplayFast.get4 done.1 2] = [0x40008100400a000000440001000000000000080408400000410200084000000, 0x4000000000000000000000000000000808000000000000080000000, 0x4000000000000001000000000000000000000000000000088000000] := by rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem collect (f : Nat → Bool) (c : Claims f s0) : ∀ m ∈ [0x40008100400a000000440001000000000000080408400000410200084000000, 0x4000000000000000000000000000000808000000000000080000000, 0x4000000000000001000000000000000000000000000000088000000], Replay.Sat f m := by
  have hs := ReplayFast.good4_fromStore2 (Replay.init c)
  have hg : ReplayFast.Good4 f done.1 := (ReplayFast.runProg_sound (st := (s0_4, ReplayFast.get4 s0_4 0)) 6 13 hs (hs 0) pr).1
  intro m hm
  rw [← outputs_ok] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact hg 0
  · exact hg 1
  · exact hg 2
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveNode0 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 46 ∧ (z i).1 = (z 0).1) ↔ False) → False := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008100400a000000440001000000000000080408400000410200084000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x40008100400a000000440001000000000000080408400000410200084000000 (by simp)
  refine peel_all [26, 31, 45, 52, 58, 82, 87, 94, 103, 156, 174, 178, 205, 207, 218, 228, 235, 250] 0x40008100400a000000440001000000000000080408400000410200084000000 hsat ?_ (by rfl)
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
    exact (j16.mp hpred)
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 47 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 46) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 46 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j17.mp hpred)
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j14.mp hpred)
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
    exact (j12.mp hpred)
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
  · change Q7.OrbitH7.ext p d 114 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j15.mp hpred)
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

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveNode1 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 46 ∧ (z i).1 = (z 0).1) ↔ True) → False := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000000000000000000000000000000808000000000000080000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x4000000000000000000000000000000808000000000000080000000 (by simp)
  refine peel_all [31, 87, 95, 218] 0x4000000000000000000000000000000808000000000000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
  · change Q7.OrbitH7.ext p d 47 ≠ false
    have hv : Q7.OrbitH7.ext p d 47 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 46) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j17.mpr trivial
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

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveNode2 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 = (z 0).1) ↔ True) → False := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000000000000001000000000000000000000000000000088000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x4000000000000001000000000000000000000000000000088000000 (by simp)
  refine peel_all [27, 31, 156, 218] 0x4000000000000001000000000000000000000000000000088000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 13 ≠ false
    have hv : Q7.OrbitH7.ext p d 13 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
    exact (j14.mp hpred)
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

private theorem collectiveNode3 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 = (z 0).1) ↔ False) → False := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16
  by_cases e0 : ∃ i : Fin 52, (z i).2.val = 46 ∧ (z i).1 = (z 0).1
  · exact collectiveNode1 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 (by simp only [e0, iff_true, iff_false])
  · exact collectiveNode0 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 (by simp only [e0, iff_true, iff_false])

theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15
  by_cases e0 : ∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 = (z 0).1
  · exact collectiveNode2 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 (by simp only [e0, iff_true, iff_false])
  · exact collectiveNode3 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 (by simp only [e0, iff_true, iff_false])
