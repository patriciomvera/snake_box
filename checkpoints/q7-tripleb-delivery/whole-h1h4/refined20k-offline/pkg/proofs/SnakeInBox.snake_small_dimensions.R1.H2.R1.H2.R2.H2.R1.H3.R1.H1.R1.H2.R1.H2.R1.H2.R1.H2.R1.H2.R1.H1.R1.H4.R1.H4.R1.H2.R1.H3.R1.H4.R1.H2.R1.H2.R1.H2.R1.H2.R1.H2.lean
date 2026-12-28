import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x15e6b5568)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x7e0ec0f81b))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1ba36c6685d)) (.fork (leaf 0x17a2744a81d) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1be33c6588f)) (.fork (leaf 0x19226444809) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1f63d4798e3)) (.fork (leaf 0x17e2c45788f) (leaf 0x12d653278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x15687c)) (leaf 0x1ce35c648c7)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1da39452865)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1ea3646a855)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1ea2d452895) (leaf 0x144e82502)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x14f8ee)) (leaf 0x2023045e8a1)) (.fork (leaf 0xfa1b435865) (leaf 0xd219c32863))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x2023846c8a1)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x106605408)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1c2344668c9)) (.fork (leaf 0x19e2bc4780f) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1e22c4568a9) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1ba344668c5)) (.fork (leaf 0xfe1dc33837) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x102145) (leaf 0x1f23a473869)) (.fork (leaf 0x1d22a452889) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1c23646b899)) (.fork (leaf 0x1b62744d893) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xd219431825) (leaf 0x4f01e)) (.fork (leaf 0x1f22e45b899) (leaf 0x14f69752c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(prev h 49 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1656c3298)) (leaf 0x1822fc5789f)) (.fork (leaf 0xf21a432829) (leaf 0x720dc1a833))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x17e2844f81f) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x19a2744888d) (leaf 0x122814))) (.fork (.fork (leaf 0xb215429815) (leaf 0x1e638c698b3)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x134e6227c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x63e)) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xf21d432835) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0xa611421803) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1ee3646b897)) (.fork (leaf 0x1422644b889) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xce19431843) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x149e8c288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1528f4)) (leaf 0x1ca324628c3)) (.fork (leaf 0xfe1bc3584f) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1ea394718a5)) (.fork (leaf 0x1c22844e891) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x13625c49883) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1762dc59833) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1021fc2f83f) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1e23bc738af)) (.fork (leaf 0x1da2f4568ab) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1f63746d85b)) (.fork (leaf 0x1422744d895) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x12222408809)) (.fork (leaf 0x17e2ec5983b) (leaf 0x1576a7290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 51 6 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(finish h)⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 93 [95, 89, 29] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x161ebc296)) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xd219c32849) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1fa3746a89d)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x19e31c4784f)) (.fork (leaf 0x1962ac45883) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1f63dc79873)) (.fork (leaf 0x1de2fc578ab) (leaf 0x13e84c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x18ff1862e)) (leaf 0x1b232463889)) (.fork (leaf 0xf21d439835) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1d239c71867)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1ae2dc4c897) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1722dc4b837) (leaf 0x1448d8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x173ee02a0)) (leaf 0x1c631461883)) (.fork (leaf 0xda1942682d) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1e639c718a3)) (.fork (leaf 0x1822844f899) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ae35469853)) (.fork (leaf 0x16228448889) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1762d459893) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1da3346284d)) (.fork (leaf 0x102a03) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1e23b4668ad)) (.fork (leaf 0x15e2b45582b) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1c23646a899)) (.fork (leaf 0x1b62ec4f89b) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x2402803004003004)) (.fork (leaf 0x1101b9) (leaf 0x15369f28e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 50 6 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 87 [85, 95, 119] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(prev h 63 7 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(inc h 55 7 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(bitC h 27 1 1 (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1696cb29a)) (leaf 0x17e2dc5789f)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xba15426845))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x13e25c4781f) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1a233c66851)) (.fork (leaf 0x19e2444788b) (leaf 0x123816))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1622bc56831) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1a23346584d)) (.fork (leaf 0xf21dc39867) (leaf 0x11a804))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1d239c728c9)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1b22e44c889) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x2023e460881)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x14ce9228a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1548f8)) (leaf 0x1ca354648c5)) (.fork (leaf 0x1021c437869) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1c629451883) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1e634c49853)) (.fork (leaf 0x16a2744a893) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x10d1b3) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1a233c6388f)) (.fork (leaf 0x18628c41803) (leaf 0xc4581300))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1de33c5786f)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1b632c4d85b)) (.fork (leaf 0x17a2844e895) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x13a2540e815)) (.fork (leaf 0x1762cc4d83b) (leaf 0x15aeae292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(inc h 52 7 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 105 [121, 73, 41] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(bitC h 24 1 0 (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 93 [89, 77, 29] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x14b8e6)) (leaf 0x1822f45a8ad)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1c23746689d)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x19e32c4784f)) (.fork (leaf 0x19623445883) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1de2c45782f) (leaf 0x12fe5827a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x15787e)) (leaf 0x1ce35c678c7)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1aa3144a855)) (.fork (leaf 0x16e2644b893) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x145e84506)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x150870)) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xfa1b43584d) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1ce394718a3)) (.fork (leaf 0x14227c4e891) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1a224447889) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x16e2d4598a3) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1da374688cd)) (.fork (leaf 0x1021e43b859) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1f23a4728a9)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1f23646b899)) (.fork (leaf 0x17627c4d893) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x7506a)) (.fork (leaf 0x1722d454839) (leaf 0x14785e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(pinD h 50 1 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(pinD h 55 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x14d8ea)) (leaf 0x17e2ec5b83f)) (.fork (leaf 0xde1b43582b) (leaf 0xee1cc1b833))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1be27c4d897) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1a233c668c9)) (.fork (leaf 0x19a2744680d) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xea15429815) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1622bc568a9) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1b6334658c3)) (.fork (leaf 0xea1942a835) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1722644a889) (leaf 0x129822))) (.fork (.fork (leaf 0xd619431823) (leaf 0x2023fc70881)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x14be9028a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1538f6)) (leaf 0x1ca354628c3)) (.fork (leaf 0xfe1bc3384f) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1ca38c52865)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1e635c69893)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x12681c))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1e62ec598a3) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1de344678cb)) (.fork (leaf 0x14622c41803) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x1de39c678af)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1be36c4d85b)) (.fork (leaf 0x13a26c4681d) (leaf 0x12d82a))) (.fork (.fork (leaf 0xde1a433847) (leaf 0x13a2340e80d)) (.fork (leaf 0x17e2ec4d83b) (leaf 0x1596ab292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(pinD h 52 1 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 103 [104, 101, 119] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 93 [95, 77, 29] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x102a03) (leaf 0x14c868)) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1d21e434867) (leaf 0x7e0ec1782b))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x17e2844f897) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1de33c4784f)) (.fork (leaf 0x15a2744688b) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1f63cc718b3)) (.fork (leaf 0x17e2bc4782f) (leaf 0x133e6027c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x2b9)) (leaf 0x1d232462889)) (.fork (leaf 0xea1cc32835) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1ee39c71867)) (.fork (leaf 0x1171a5) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1ae2dc4f897) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1021842e821) (leaf 0x110a1f)) (.fork (leaf 0x17e2dc4b837) (leaf 0x148e8a288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x176ee65ca)) (leaf 0x1c632c61883)) (.fork (leaf 0xfe1bc35867) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1d239471865)) (.fork (leaf 0x1822844e899) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1e6354698c3)) (.fork (leaf 0x12e25449883) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x10f1f5)) (.fork (leaf 0x1e62d459893) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1da3344684d)) (.fork (leaf 0x1021fc3b86f) (leaf 0x11d88a))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x1da3945686d)) (.fork (leaf 0x1762bc5588b) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1b23544c859)) (.fork (leaf 0x1b62ec4d88b) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x11620c05803)) (.fork (leaf 0x1f62f45d89b) (leaf 0x1488e0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 0 (by decide)),(pinD h 51 0 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(start h 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(prev h 56 6 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(bitC h 57 1 1 (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 93 [94, 77, 125] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x16bed029c)) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x116a2b)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1c234467891)) (.fork (leaf 0x15e27c4788b) (leaf 0xd4da2342))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1822c457891) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1da374668cb)) (.fork (leaf 0xfe1dc39837) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1722a453889) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1f23646b8d5)) (.fork (leaf 0x17627c4e89b) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x5)) (.fork (leaf 0x1822e45b8a9) (leaf 0x14685c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1558fa)) (leaf 0x1ae324638c3)) (.fork (leaf 0x1e61dc39853) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1d239452865)) (.fork (leaf 0x1c62ac51883) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x1aa2744c895) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x1ee39c6b877)) (.fork (leaf 0x16a2cc52895) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1a233c4784f)) (.fork (leaf 0x13224444809) (leaf 0xc658523e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x2023c4748b1)) (.fork (leaf 0x17e2c4578a7) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xee0dc19817) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1ba2f45089d) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x4207c0e81b)) (.fork (leaf 0x1f62ec4d83b) (leaf 0x15d6b3564)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 53 5 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(conC h 10 (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 10 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(pinD h 60 1 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 59] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 93 [77, 125, 29] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x15eeb656a)) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x398370680ce18823026) (leaf 0x13e26c0f81b))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1ba2744681d) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1de33c6588f)) (.fork (leaf 0x11e23445883) (leaf 0x120810))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x1de2c45788f) (leaf 0x13d84a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1887092ac)) (leaf 0x1ce33c638c3)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ea39462865)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1ea35462895)) (.fork (leaf 0x115195) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x2023e4748b9)) (.fork (leaf 0x1ea2d452835) (leaf 0x145683504)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x16fed829e)) (leaf 0x2023045c8a1)) (.fork (leaf 0xda1ac3282d) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1e639c728e3)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x106e0640a)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1c234466891)) (.fork (leaf 0x14224447889) (leaf 0x124818))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1e22c456891) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1a23346288d)) (.fork (leaf 0x106a0b) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1d239c54869)) (.fork (leaf 0x1d22c454889) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1b62744d88b) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0x6a054)) (.fork (leaf 0x1f22e45b839) (leaf 0x15069928c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(prev h 49 7 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(inc h 61 6 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 90 [82, 122, 26] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(inc h 54 6 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 92 [91, 124, 28] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x165ec4298)) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1d21a432849) (leaf 0xea1cc1a833))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x19a2b44e88d) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x1e638c59873)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x13f84e))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1b633c668cb)) (.fork (leaf 0xfa1d432835) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x16e2bc538a3) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ee35c63897)) (.fork (leaf 0x1b22644b889) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x1458da)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x17aeee2a4)) (leaf 0x1ca334628c3)) (.fork (leaf 0xde1ac2782f) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1822844e821) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1b635c69853)) (.fork (leaf 0x16626c49883) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1e62dc59893) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x20220438841) (leaf 0x11e80c))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x17a2c4568a5) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1be36c6585b)) (.fork (leaf 0x17a2744d895) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x15222414809)) (.fork (leaf 0x1f62fc5d8ab) (leaf 0x149862)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 51 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(inc h 57 7 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 93 [95, 85, 125] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1626bd296)) (leaf 0x17a2b44e83d)) (.fork (leaf 0x1d21a433865) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ba3344e85d)) (.fork (leaf 0x14227c4d897) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1de37c6784f)) (.fork (leaf 0x15a2444688b) (leaf 0x121892))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1ee3cc59873)) (.fork (leaf 0x17e2bc5388f) (leaf 0x13365f27c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x2b5)) (leaf 0x1a232462889)) (.fork (leaf 0xfa1d439835) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1de39c71867)) (.fork (leaf 0x3483905a0a814a28842024) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x16e2cc53897) (leaf 0x148689288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1518f2)) (leaf 0x1a631c61883)) (.fork (leaf 0xe21bc3584f) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x3c43a8730e41c630851062)) (.fork (leaf 0x1822844f891) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1a22c448889) (leaf 0x12589a))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x1ea3545a875)) (.fork (leaf 0x1e62d4598a3) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1da3746684d)) (.fork (leaf 0x1021f43683d) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1762b45588b) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1b235464859)) (.fork (leaf 0x1b627c4d81b) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x17e2f45d83b) (leaf 0x1546a128e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 50 7 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(start h 2 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(low h 82 [81, 84, 90, 66, 114, 18] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(pinD h 56 1 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(low h 113 [114, 115, 117, 97, 81, 49] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 93 [94, 95, 29] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x14e86c)) (leaf 0x17e2dc5783f)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xea1942a845))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1be27c4781f) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1e2344678c9)) (.fork (leaf 0x19e27c4888f) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1e22c4578a9) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1da334658c5)) (.fork (leaf 0xf21dc33837) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x18a19422843) (leaf 0x1d239c72869)) (.fork (leaf 0x15229c52889) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0x1c23646b8d5)) (.fork (leaf 0x13e2744d893) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x2023c460881)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x14d69328a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x181efc2a8)) (leaf 0x1aa33462845)) (.fork (leaf 0xea1cc29833) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1ea3a472865)) (.fork (leaf 0x16629c51883) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x1aa2d44a893) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1111b3) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1be3446788f)) (.fork (leaf 0x110a1f) (leaf 0x11f80e))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x2023c4768e9)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1422744a81d) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1762ac4d83b) (leaf 0x14a8e4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(inc h 59 7 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(bitC h 24 1 2 (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(conC h 7 (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 93 [85, 77, 29] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1616bb296)) (leaf 0x1822f45689d)) (.fork (leaf 0xe21a433865) (leaf 0x15a29416825))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ba3546689d)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1be33c6384f)) (.fork (leaf 0x19623c45883) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1f63dc798d3)) (.fork (leaf 0x15e2ac5388f) (leaf 0x130e5a27a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x18bf102ae)) (leaf 0x19231c62889)) (.fork (leaf 0xf21d439865) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1d239c718c7)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x16e27c4c897) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x17e2e45b897) (leaf 0x146685508)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x172ede2a0)) (leaf 0x19631461883)) (.fork (leaf 0xda1ac2682d) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1e6394718a3)) (.fork (leaf 0x1c22844f89d) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x16224446889) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1da3446684d)) (.fork (leaf 0x1021e43a869) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x1d239454869)) (.fork (leaf 0x1762bc568ab) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0xea0f41a815) (leaf 0x1b235c4c859)) (.fork (leaf 0x17627c4d88b) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x2102202402803004)) (.fork (leaf 0x3703e0600b91682a04c038) (leaf 0x15269d28e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 50 5 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(inc h 62 6 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(inc h 55 5 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 10, 58] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 92 [90, 96, 84, 76, 124, 28] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x168eca29a)) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1be35c6789f)) (.fork (leaf 0x13e26c4781f) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1e2344678cd)) (.fork (leaf 0x13e2444788b) (leaf 0xd259d338))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1622bc56891) (leaf 0x13766727e))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1b633c658c3)) (.fork (leaf 0x1ea1d432835) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1e23a4738e5)) (.fork (leaf 0x16e2bc53827) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1722844c889) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xe619431843) (leaf 0x2023f470881)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x14c69128a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x17e6f52a6)) (leaf 0x1ca334648c5)) (.fork (leaf 0x10616f) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1da3a4728c5)) (.fork (leaf 0x14e29451883) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1e636c698c3)) (.fork (leaf 0x16a2644a893) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x3643c85d0b416628849032) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1a233c6584f)) (.fork (leaf 0x14624c41803) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x1de39c5786f)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1ba2744d81d) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1762cc5583b) (leaf 0x159eac556)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 52 6 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(inc h 58 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 89 [90, 93, 81, 73, 121, 25] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 93 [89, 85, 29] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x164ec2298)) (leaf 0x1822fc5b8af)) (.fork (leaf 0x1d21c434865) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1be2844f88f) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x19a2b44688b) (leaf 0xced96242))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1f63cc69873)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x2bd)) (leaf 0x1d234464889)) (.fork (leaf 0xea1cc2a835) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ce38c53867)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1ae2dc4b817) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x2023f47d8bd)) (.fork (leaf 0x16e29c4b837) (leaf 0x14968b288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1776e75cc)) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xde1ac3382f) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1da394718c5)) (.fork (leaf 0x1422744c821) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1e635469853)) (.fork (leaf 0x16625449883) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1762dc59893) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1021fc3b83f) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1da3345686d)) (.fork (leaf 0x15e2ac4582b) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ba36c6985b)) (.fork (leaf 0x10d19b) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x14620c11803)) (.fork (leaf 0x1f62f45d83b) (leaf 0x1566a5290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 51 5 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(start h 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(prev h 56 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 85 [87, 69, 21] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(bitC h 12 1 0 (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 93 [94, 125, 29] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x16ced229c)) (leaf 0x118a2f)) (.fork (leaf 0xe21b43584d) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x2023846f8a1)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1e234467851)) (.fork (leaf 0x19e2bc4788b) (leaf 0xd55a3344))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1622bc48831) (leaf 0x139e6c280))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1ba3346584d)) (.fork (leaf 0x1ee1dc39867) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1622a452889) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1b235c6a859)) (.fork (leaf 0x13e2744d81b) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x7)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x14ee9628c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1857032aa)) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1e61cc31833) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ea3b472865)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1b235462855)) (.fork (leaf 0x1aa2d44e895) (leaf 0x12781e))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1722d452835) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x19e32c6388f)) (.fork (leaf 0x19224444809) (leaf 0xc758723e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x1de2c4578a7) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x13a2544681d) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0xba16c0e81b)) (.fork (leaf 0x1822f45d8ad) (leaf 0x15deb4566)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 53 7 (by decide))⟩,(conC h 11 (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 10 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(inc h 60 7 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 90 [92, 82, 26] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 94 [93, 96, 86] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x15eeb6294)) (leaf 0x17a2ec5689d)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xbe16c0f81b))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1ba2744a81d) (leaf 0xfc5f125c)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1be33c6584f)) (.fork (leaf 0x1922a444809) (leaf 0xc8589310))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1f63d479873)) (.fork (leaf 0x1de2fc588af) (leaf 0x12de54278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1568fc)) (leaf 0x1ae33c638c3)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1ea394628a5)) (.fork (leaf 0x16a2b4528a3) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1ea3746a855)) (.fork (leaf 0x10e195) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x2023e4748d9)) (.fork (leaf 0x16a2944a835) (leaf 0x145683286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x16f6d729e)) (leaf 0x2023045c8b1)) (.fork (leaf 0xda1ac3284d) (leaf 0xda1ac32863))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1e2344668c9)) (.fork (leaf 0x12223c46889) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1822c456891) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1da344668c5)) (.fork (leaf 0x1ee1dc33837) (leaf 0xb8569236))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1d239c64869)) (.fork (leaf 0x1722c454889) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x1c23646b859)) (.fork (leaf 0x1762744d88b) (leaf 0xeddd43a6))) (.fork (.fork (leaf 0xea19431845) (leaf 0x5b036)) (.fork (leaf 0x1722dc4c839) (leaf 0x14fe9828c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 49 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(inc h 54 5 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 17 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1656c3584)) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x1d21e434865) (leaf 0x7a0ec1a833))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1be2844f81f) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x19a2b44888d) (leaf 0x122894))) (.fork (.fork (leaf 0xba15429815) (leaf 0x1e638c69873)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x134e624c2))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x19e334658c3)) (.fork (leaf 0xfa1d432855) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1be35c69897)) (.fork (leaf 0x1722644b889) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xce19431823) (leaf 0x2023fc7d8df)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x149e8c516)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x17a6ed2a4)) (leaf 0x1aa334628c3)) (.fork (leaf 0xfe1bc3582f) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1ea39471865)) (.fork (leaf 0x14227448821) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1b635c69893)) (.fork (leaf 0x16625c49883) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1e62dc598a3) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1e23bc678af)) (.fork (leaf 0x1da2b45588d) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1ba2844e89b) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1322240c809)) (.fork (leaf 0x17e2ec5589b) (leaf 0x157ea8290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(prev h 51 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(inc h 57 6 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 93 [95, 85, 77] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x161ebc576)) (leaf 0x1fa2f45689d)) (.fork (leaf 0xd219c32829) (leaf 0xee19c1b827))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1fa3746689d)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1de37c6788f)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x121812))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1de2bc5588f) (leaf 0x132e5e27c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x2b3)) (leaf 0x1d232463889)) (.fork (leaf 0xfa1d439865) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1de39c718c7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x16e27c4b893) (leaf 0x128820))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x17e2dc59897) (leaf 0x147e88288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x151872)) (leaf 0x19631c61883)) (.fork (leaf 0xe21bc35867) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ce38c51863)) (.fork (leaf 0x1c22844f899) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1b6354698c3)) (.fork (leaf 0x1a228448889) (leaf 0x12581a))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x19a3144684d)) (.fork (leaf 0x1021f43a86d) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1762b4558a3) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x1f23646a8c9)) (.fork (leaf 0x17627c4d81b) (leaf 0xf15db256))) (.fork (.fork (leaf 0xda19422825) (leaf 0x640a813024043084)) (.fork (leaf 0x17e2f45d89b) (leaf 0x153ea028e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(prev h 50 6 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(start h 1 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 91 [89, 95, 75] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 93 [94, 95, 77] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1696cb594)) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xda19426845))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1be35c4f85f)) (.fork (leaf 0x17e27c4b81f) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1c2344678c9)) (.fork (leaf 0x15e27c4888f) (leaf 0x123896))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1822c4578a9) (leaf 0x137e684ce))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ba334658c5)) (.fork (leaf 0xf21dc39837) (leaf 0xb4561234))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1d239c728a9)) (.fork (leaf 0x1101a7) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0xeadce252))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x2023c470881)) (.fork (leaf 0x1722dc5a899) (leaf 0x14ce92522)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1816fb2a8)) (leaf 0x1ca354668c5)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x15629c51883) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1aa34c62855)) (.fork (leaf 0x1aa2744a893) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x10f1b3) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1a233c6384f)) (.fork (leaf 0x10ea1b) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x2023c4778d1)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1ba2844e895) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0xea1541a815)) (.fork (leaf 0x1f62ec5589b) (leaf 0x15b6af292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(prev h 52 7 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(inc h 59 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(bitC h 24 1 1 (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(conC h 6 (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 93 [85, 77, 125] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x160eba296)) (leaf 0x1822f45a89d)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xda19416825))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1be33c6388f)) (.fork (leaf 0x13623c45883) (leaf 0xca58d240))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1ea3cc59873)) (.fork (leaf 0x17e2bc558a7) (leaf 0x13065927a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1578fe)) (leaf 0x1ae33c63847)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1de3a4738e3)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1ae2644b893) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1722dc59897) (leaf 0x146685286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1508f0)) (leaf 0x18e31461883)) (.fork (leaf 0xfa1b43582d) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1e6394718c3)) (.fork (leaf 0x1822844f89d) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ae354698c3)) (.fork (leaf 0x14224446889) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x1f23d4728d5)) (.fork (leaf 0x16e2d459893) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1ba3446684d)) (.fork (leaf 0x1021e43b839) (leaf 0xba56d236))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1d239464869)) (.fork (leaf 0x15e2b4558a3) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1f23646b859)) (.fork (leaf 0x1b627c4d893) (leaf 0x12b826))) (.fork (.fork (leaf 0xda1a432825) (leaf 0x79072)) (.fork (leaf 0x1722d44c839) (leaf 0x1478de)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 50 4 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 87 [85, 83, 95] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 91 [92, 89, 75] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1686c929a)) (leaf 0x17e2ec5789f)) (.fork (leaf 0xde1ac3182b) (leaf 0x1722d41c835))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x13e26c4b81f) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1c2344678cd)) (.fork (leaf 0x19a2b44680d) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1822c4578ad) (leaf 0x136e664ca))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1b63346588b)) (.fork (leaf 0x1ea1d432855) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1b22644a889) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x2023fc60881)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x14be9051e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x17def42a6)) (leaf 0x1aa334648c5)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x10e1a1) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1e635c69853)) (.fork (leaf 0x13a2644a893) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1e62ec59893) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1a233c6588f)) (.fork (leaf 0x18622c41803) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x1de39c6786f)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x1b634c6585b)) (.fork (leaf 0x17a2744d81d) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xde1a433827) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1f62fc5d83b) (leaf 0x159eac292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(inc h 52 5 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(inc h 58 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 93 [95, 125, 29] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x14c8e8)) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1d21a433829) (leaf 0xde1ac1782b))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x14227c4b81f) (leaf 0x1005f925e)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x19a2744688b) (leaf 0xce595242))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1f63cc71873)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x2bb)) (leaf 0x1b234464889)) (.fork (leaf 0x1ea1d439865) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1ce38c63867)) (.fork (leaf 0x15e2a4538a3) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1be3646b897)) (.fork (leaf 0x1ae27c4b817) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x148e8a512)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1776e72a2)) (leaf 0x1c634c61883)) (.fork (leaf 0xde1ac3384f) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x1c22844e899) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1e635469893)) (.fork (leaf 0x13625449883) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1161f5)) (.fork (leaf 0x1762dc598a3) (leaf 0x13e6754e8))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1021fc3b85f) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1762bc5582b) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1be3746d85b)) (.fork (leaf 0x3343685d09e1362484501a) (leaf 0x12c828))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x12620c09803)) (.fork (leaf 0x17a2ec4d83b) (leaf 0x155ea4290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(start h 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(inc h 56 7 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(bitC h 57 1 4 (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(prev h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(low h 77 [79, 73, 69, 93, 109, 13] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 93 [94, 77, 29] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x16c6d129c)) (leaf 0x17e2bc4f83f)) (.fork (leaf 0xe21b435865) (leaf 0xba16c2a853))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x2023846f8d9)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1c234467851)) (.fork (leaf 0x19e27c4788b) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1e22c457891) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1ba3346588d)) (.fork (leaf 0xee1cc33837) (leaf 0xb6565234))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1e23a473869)) (.fork (leaf 0x1d22a453889) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1b235c6a899)) (.fork (leaf 0x1b627c4e89b) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x85)) (.fork (leaf 0x1822e45b899) (leaf 0x1468dc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x184f022aa)) (leaf 0x1ce324638c3)) (.fork (leaf 0x1e61cc31853) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1c62cc51883) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1b235462895)) (.fork (leaf 0x1aa2d44c895) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x143856))))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1de33c658c7)) (.fork (leaf 0x15224444809) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1622bc5388f) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x17a2844e81d) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x15deb4294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 53 6 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 102 [101, 110, 70] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(inc h 60 6 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 103 [101, 99, 119] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x14b866)) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x1422741081d))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1c23746a89d)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1de33c6584f)) (.fork (leaf 0x13623445883) (leaf 0x120890))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1622bc4782f) (leaf 0x12f65727a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x188f0a2ac)) (leaf 0x1ce35c638c3)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1ca31452865)) (.fork (leaf 0x15a29451825) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1ea35462855)) (.fork (leaf 0x13e2644b893) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1ea2d44a835) (leaf 0x145e84286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1706d929e)) (leaf 0x202304588a1)) (.fork (leaf 0x1da1b435865) (leaf 0xde1ac33863))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1ce394718c3)) (.fork (leaf 0x14227c4e899) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1e234466891)) (.fork (leaf 0x16224447889) (leaf 0x124898))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1a23346284d)) (.fork (leaf 0x1021e43b869) (leaf 0xb956b236))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1d22e454889) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1b235c64859)) (.fork (leaf 0x1b62ec4e89b) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x73066)) (.fork (leaf 0x1822e45a8a9) (leaf 0x150e9a28c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(pinD h 50 0 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(inc h 61 7 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 82 [81, 86, 18] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 90 [74, 122, 26] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(inc h 54 7 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x165ec4586)) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1d21a432829) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1be36c6789f)) (.fork (leaf 0x17e27c4d897) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x15a2744680d) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1e634c59873)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x13666527e))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x19e3346588b)) (.fork (leaf 0xfa1d42a835) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x1422644a889) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xd619431843) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x14b68f28a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x153876)) (leaf 0x19a31461845)) (.fork (leaf 0x1de1bc3584f) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1ca38c62865)) (.fork (leaf 0x1c22844e821) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1e635c698c3)) (.fork (leaf 0x1a626c49883) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1e62dc59833) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x12622c41803) (leaf 0x11e88c))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1da2c4568a5) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1f637c6d85b)) (.fork (leaf 0x13a26c4a81d) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x19222424809)) (.fork (leaf 0x1f62fc5d89b) (leaf 0x1498e2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(prev h 51 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 98 [97, 102, 34] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 89 [91, 121, 25] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 93 [95, 77, 125] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1626bd578)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1d21c434867) (leaf 0xda1ac1682b))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x14227c4b88f) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1be33c4784f)) (.fork (leaf 0x19a2444688b) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1a61cc2a853) (leaf 0x1f63cc718d3)) (.fork (leaf 0x15e29c4782f) (leaf 0x13365f4bc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x2b7)) (leaf 0x1b232462889)) (.fork (leaf 0xea1cc32855) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1ee39c718a7)) (.fork (leaf 0x10f1a5) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1ae2dc4b893) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x16e2cc53837) (leaf 0x148689510)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x176ee62a2)) (leaf 0x1a632c61883)) (.fork (leaf 0xe21bc3582f) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1181e3)) (.fork (leaf 0x1c22844f891) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1b635469893)) (.fork (leaf 0x340580a012223846010) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x3e83f07c0f51c83505a074)) (.fork (leaf 0x16a2cc51833) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1ba3344684d)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x11d80a))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1da394668ad)) (.fork (leaf 0x1762bc558a3) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1f23646a899)) (.fork (leaf 0x1b62ec4d893) (leaf 0xf1ddc3b6))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x17a2ec5983b) (leaf 0x148860)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(prev h 50 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 105] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(start h 3 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 91 [89, 83, 27] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(inc h 56 6 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(bitC h 48 1 5 (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(low h 122 [124, 126, 114, 106, 90, 58] (by decide))⟩,⟨(up h 89 [90, 81, 25] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 18 6 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 93 [94, 89, 29] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x14e8ec)) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1a233c64851)) (.fork (leaf 0x19e2bc4888f) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1622bc54831) (leaf 0x1386694d0))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x19a32c6288d)) (.fork (leaf 0xfe1dc39867) (leaf 0xb5563234))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1622a453889) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x13e2744d88b) (leaf 0x12a824))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x20238460881)) (.fork (leaf 0x1722dc5a839) (leaf 0x14d693524)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x15587a)) (leaf 0x19e324638c3)) (.fork (leaf 0x1e61d439853) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1d239462865)) (.fork (leaf 0x1c629c51883) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1ba3646a855)) (.fork (leaf 0x16a2744c895) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1722d459835) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1de3446784f)) (.fork (leaf 0x112a23) (leaf 0x11f88e))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x2023c4748d1)) (.fork (leaf 0x1622bc558a7) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1c23746d89d)) (.fork (leaf 0x1422744681d) (leaf 0x12e82c))) (.fork (.fork (leaf 0xee1bc33827) (leaf 0x13e25c0f817)) (.fork (leaf 0x1f62ec5583b) (leaf 0x15d6b3294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 90 [89, 92, 26] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(conC h 8 (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 19] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 93 [85, 125, 29] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1616bb574)) (leaf 0x17a2d45689d)) (.fork (leaf 0xf21a433865) (leaf 0xea1941a825))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ba3546685d)) (.fork (leaf 0x3705009d1342504601c) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1de33c6384f)) (.fork (leaf 0x19626c45883) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1f63dc798b3)) (.fork (leaf 0x17e2bc5588f) (leaf 0x13165b27a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x18c7112ae)) (leaf 0x1a232463889)) (.fork (leaf 0xf21d439855) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1d239c718a7)) (.fork (leaf 0x15a2a452825) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1ae27c4c897) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1722dc53897) (leaf 0x144858)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1736df2a0)) (leaf 0x1a631461883)) (.fork (leaf 0xfa1b43284d) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1e639c718c3)) (.fork (leaf 0x14227c4e821) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ae35469893)) (.fork (leaf 0x1a224446889) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1762d4598a3) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1a23344684d)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x101147) (leaf 0x1e23b4728ad)) (.fork (leaf 0x15e2b45588b) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1b627c4d88b) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xea1b432845) (leaf 0x610a212422843084)) (.fork (leaf 0x3703e0600b916c2d04c038) (leaf 0x152e9e28e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(prev h 50 5 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(inc h 62 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 82 [84, 86, 18] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(inc h 55 6 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 92 [91, 90, 96, 76, 124, 28] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x168eca592)) (leaf 0x17e2ec5783f)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x20230440841))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1be35c6785f)) (.fork (leaf 0x17e27c4d81f) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1a233c66891)) (.fork (leaf 0x15e2444788b) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1e22c4578ad) (leaf 0x1376674cc))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1b633c6588b)) (.fork (leaf 0x1ea1d42a835) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1ce2bc53827) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1b22844c889) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xe619431823) (leaf 0x2023e470881)) (.fork (leaf 0x1822e45b8b5) (leaf 0x14c691520)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x154878)) (leaf 0x19a32462845)) (.fork (leaf 0x1021c43786d) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1da3a472865)) (.fork (leaf 0x16629451883) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1e636c69893)) (.fork (leaf 0x1aa2644a893) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x3643c85d0b61682cc51032) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1be344678c7)) (.fork (leaf 0x18624c41803) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1fe3bc678af)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1f636c6585b)) (.fork (leaf 0x1422744a88d) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0x7a0d40e815)) (.fork (leaf 0x1f62ec5989b) (leaf 0x15a6ad292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(prev h 52 6 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 58 [42, 26, 122] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 89 [90, 91, 93, 81, 121, 25] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 93 [89, 77, 125] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x164ec2582)) (leaf 0x1822fc5b89f)) (.fork (leaf 0xf21a432849) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x14227c4781f) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x15a2744888d) (leaf 0xcf597242))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x1f63cc59873)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x2bf)) (leaf 0x1d236464889)) (.fork (leaf 0xf21d432855) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x16e2bc548a7) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1b235c63897)) (.fork (leaf 0x13225c4a889) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ee2dc53837) (leaf 0x14968b514)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x152874)) (leaf 0x19a324628c3)) (.fork (leaf 0x1de1bc35867) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1da39471865)) (.fork (leaf 0x1822844e891) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1b635c698c3)) (.fork (leaf 0x1a625449883) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x13ee764ea))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1021fc3785f) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x1e23bc738cf)) (.fork (leaf 0x17a2c4568ab) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ba36c6585b)) (.fork (leaf 0x11219b) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x18620c21803)) (.fork (leaf 0x17e2ec5989b) (leaf 0x156ea6290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(prev h 51 5 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(start h 7 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(prev h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(bitC h 12 1 2 (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 93 [95, 89, 77] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x14f86e)) (leaf 0x2023045f8b9)) (.fork (leaf 0xe21b43582d) (leaf 0x20238440861))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x2023846c8d1)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1a233c48851)) (.fork (leaf 0x19e2bc4f88f) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1822c4568a9) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1da3346584d)) (.fork (leaf 0x1ee1dc39837) (leaf 0x11b806))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1722a452889) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1762744d893) (leaf 0xed5d33a4))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x87)) (.fork (leaf 0x1722dc54839) (leaf 0x14f69728c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x185703604)) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1e61cc29833) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1da39462865)) (.fork (leaf 0x15a2a4528a3) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ea3646a895)) (.fork (leaf 0x1aa2744a815) (leaf 0x12789e))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1ea2e45a895) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1de37c678cb)) (.fork (leaf 0x15226444809) (leaf 0xc758730c))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1ee3d479873)) (.fork (leaf 0x1622bc5382f) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1ba2f44e895) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x13a26c0e81b)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x15e6b5294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 17 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(prev h 60 7 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 103 [101, 111, 119] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xdf618c831b046d0dee1a2899106f326ec12343778d4e294433e43518e4a31d438f434f81fa03fc121434d96aa2d1c243434b9296253c11c4349872626dc4d84345931a07a44c8434185be0cfe187830b046d0cf618a8313046d0cee23384368673424485042cf859e3b5a19bc2cf1da90cd61678ed286670b3c7684331859e3b3a146c28d1bcd0cbe1468de4865b0a346f1432b851a3782194c28d1bbd0a6e14d8dd8864f0a6c6ea43258536374a191c29b1ba10c8614d8dce85430a846da431f854236ca18bc2a11b610c461508dae86130a846d6430780163692182c2bf1a9d0c0e15f8d4c85f70afc6a542f9857e352217bc0cd1a510ad615a8d1885e30ad468b42b98572342a162c2b91a110a7e67d82c5053e33b2173c2c519d10b965a3857d0f110b8e5b58889153d0b7e1b4835885b31c9462e872285af119c16ac6a10e450b4e394868b0de10196032823685a303d45e042cf9d96000476642cd8f5e1ec43d987b5048e0b064a2894717ad0af614886ab0f450aa63788c530ddd0a966908d230afd0a866d4826d1b550a6e6e58dcd0d5d0a666db8c0d1b710a5e6f486d11bd50a366ed82751bb903766ca8d93180e35a2067cd7d01ba35fa005c00b1b1e35f46bf80e500160a8c15f8d8f019e34fc6a78d6100160afc0668d8f019e36446ba8d771ad235746a682cd1a7503966a98c051aa9033e6bf8d7d1a622fdc699400b859e033c15f8d510546350c15e8d2f056a347c072829705320a6c150828d0016427c84e8cae8017002c65e428d851a332a150c2a519a90a6e1508ce285330a6c6794297852e340a072c2a91a21033e15f82a3019a0ad415c8d651ace354c6aa8d4f1a7e35046988d331a56346468580e5053e0a646758ced19ce336c0678cd881cb33ec67a8cf701ca0b02167c2bf054603346bc8d7b1ad20b1c6b08d4f1a820b366948d2117e2348a163cd691aa62ffc6aa42c5858a335c12d8cd8858b0a6466d42c18c4a2f0215fcd4504e2351a151c0cd057a34b2066c2bf05820a8c14f829919fa33fc67b8ceb19da339c66d80cd19b10b0615c8d0c857f0ad468d42bd857a0ae41548d0e857b0ad468e42b99a0a000c68342b59a26099468a42a9852e0a8c680429785360a5c678429b85420a6c67042a1854a0a8466942a5854a0aa484e909b19590aa60058cba854b0a3466442a3852e0a7c677429785360a5c66f429b85420a6c66842a185420a8c84d909919550a8e0058cb885430a34663429f852e0a6466e429785360a5c667429b85360a7c84c909719510a7e0058cb685370a346624299852e333414c829b212a424c652429b801632ca14cc28d19810a5e14b8299212e42546534299801632d214bccc3051b2ef465f400b977232c2004c00918a2002a140c009189e002a13fc009189a002a13ec0091896002a13cc009187e002a003c009185e002a002c00517ce001a13ac00517ca001a138c00517c6001a001c00517c2001a000c00117be000a136c00117ba000a132c00117b6000a12dc00117b2000a123cbbf17762f4a121cbbd17722f4211ccbbb177e2f3a11bcbb9177a2f32116c00b176e0022114c00b176a0022112c00b17620022111c00b17560022110cba50015087e5d1800a84232e84005420f973a002a106cb9b0015082e5c2800a84132e0c005420796fe002a102caf90015080657b800a83ff2bcc00541fd947e002a0fcca3d001507de51d800a83eb227c00341ef913a001a0f6c89b000d07ae44c800683d3225c00341d5912a001a0e8c893000d073e4488006839b223c00341cb911a001a0e3c8590005071642980028387213c00141c19096000a0dfc841001506f63638006836f1b1400341b58d86001a0d9c6c1000d06ae35f800683531af4003418b8d76001a0c2c6b9000d060e35b800683031ad4003417d8cf2000a0bdc677000505e633a800282ef19cc00141758ce2000a0b4c66f00050596336800282a716c400341518b5e001a0a7c5ad000d05362d58006829716a400341498b4e001a0a3c5a5000d05162d180068287168400341418b3e001a09fc567000504f62b280028277158c00141358ac2000a099c55d000504c62ac8002825f155400341218aa6001a08fc551000d04762a780068233153400341178a96001a08ac549000d044e2a3800682231514003410d8a86001a083c511000503a6286800281af142c00140d38a12000a067c507000503362828002816f001c28180048167001c28080048163001c27f80048133001c27e8004812f001c27d8004812b001c27c80048127000c27880008123000c2778000811f000c2768000811b000c27580008117000c27480008113000c2738000810f1384004408587320022041c2d500090206152800080f70a8400040798536002203bc297001101d60a8800480e7053c002406982960012032c1190001018604c800480bf025c002405d812a001202dc09300090166048800480af0234002405581160012029c0890009012602e8004808b016c002403f80b20012015c057000900a602a8004804f00ac000402580520002011c027000100860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x96c00180eb08ae12f420581f1106a167409e881509b209345e5819d098504f60128023004e00bc01a802b006600c4075840b0b3a12f422b81f1106a000c12d84bd0c12168c266813d0f561aaa2c1c4d51791132e35584ca898f3d847bb44c38b06130a0f8cbf503e22f04263824c8b4b3f5c13c8fd88acf41ac2b34457804a008c013802f006a00ac019803101d6102c25e800304b6139c5e0859d17ea12f440186090b7e20bc2d18bc909aa2f2c22b844e8b4712ac266840904721a940b487aa8b4330f4243459f874a120a2c2c8030a12102443585790ae616122cdc87f048d161611c82470da606a22c1c3f516de287c64687a706ae06144b589ab06f1130e261858192c225ac1ab456d8aa6157455245058a0a41d22b3c50520e515962dd860a8ac71b2c35383f28ac32e445d3455f96ca2d745eb455b873e13d22a7c54f0c7d1536278854d0ab515760f581ef11b5156e37d870d0dd915661278c230495155640185b90c15154e0e581cd11b515462a588308a9f3164320454d8bca17c431f4547873a10b20d4c6ed03521baa251c14d094514360da81ab0dd1128e251824689d313a43b183f483632dac28640eb836203ac2cd8a33004e00942a3883b0a7e13c22a5ca370a7e13c22a3ca3301d6166c277824f1846092a28ac5b50ad1142e0db81b30dd1134e50a89ff06b111c650684e709b21312200c4df134d06c60188033006a009c012800317821674073840103622f2422fcbcb141a117c0cd824a88bf2f2c26a88030d9a12ac37681a9145e1424238845e894711c40f688da88bf2f2c44483a5094510a624e8484836310045e080e70b3a2f2401a8033004a00bc5e58031141a009c26a800304b60e340d883b1085228bc40186cd08be182430384ab0dda16fc0d4847d094621f444184d3047205a427a88230f5510a60cd824a8363009401a8031141a009c26a8a2f15d2222423581b1111228bc0188033005e00d4001825b10061b3422f84290c0e1bb40d48b7708fa26a20d8c479049613640d88515083113d65e584bb08d1128e5e589af13520c745bd8481184a122220ccb7709e910060188027004a00d45e0859d01ce00cc12d8401179228342a3824b1846093a200cbc9178216740738027004a152c5178031006600bc01a80270006096c40186cd0832128c20184ab0dda06a450686090c0e1fa423e846f073a10b428584008a97092c611824e8a932dac1e883fb029a091a2a3ca2f093e100c284800310061b3425586ed035211c4237887d048e15e2238c14d08e11516394867f0de5150e366881909bb1cac391449f894622245b5849f09b914b6395872f17ad11ce13e84728a53406420a901a88e710ec206845308e51456380870f0dd91446578842c8a1f249462e89228a1b22244d3450b91e223f446f450991ba324c46d450793922f5a282d06f04fe41c2281c8a912da217c42e44ed8e3a1b7c38d44c396de130c4d683fb09d914063558a9e89e313c45e044e989be2dbc27444ff8302060c37444fd8d4a137a277cbc10a7e13ba27dc76b0ed208e227cc3b7165113de5b684f58d561e8226fc96909bd13ce4968ad111bd13c631c8c690c7513be5e0882b0b7218e2276c4eb07ea1e9c0c28153048d13ae3b28763047113a63d089a70eca1d8c441823889cf200c2dc860889cb1704304416582d205943d544e191061a9411c445f945e200c304838d08bd11e60d3824a88bf117c0b286cd0b7e11e43764457900620a43af86a916da1a8c22b87a689930594375440b897a1324401840a89bf259c11c4419945e096c006841909bb1a9c5b588890472259c4d344798dfa1bec23c823889b71eac64187a289b320540cd824c89ab2b741d2842e89a7053c0d5824689a31c6c63c871c899b181c255814f03560e6426644cf925624b45eb44cd848e21ac46d44cb96da2ba43d087650ec60edc11c8885153d132612782d1098f2054262c60918d2181a261c883134d12f650a89ff06b50f5640a83d4896b054412344af89561a0c3458239048e22a442f88dc89571bac63c86e889472ba44448b6b08ce127e4b489a688ff05d411c447d82a20e6412381e911b511e64518883123511d61ef8c3507c1100e56e8403188e10ba234cbcb032a11a2238c1e9048d11be4d78c9b135111b60fa824688d72474649891a885300c43668803006a1bac56e8428880b200c202440395ba100a234c499090d119e1db82e288c725bc3b285c10ad1117e37586f70dd1115e202835b142a182430385bf029e08e41cc88a310c6238a227c75f16da1e82219c96d047110ae3af8bca88532ba40138bc9082e10ba12ac28b04a9106e3af83f4883325a42df876b0ad1105e1d283ab05c62f2a205c40505a20d6c2dc8a150c111026451840790c62372202c9ff0b8e1822201c39d0865100622e845f0e350ffe291872d0de50fee4d381cf13590fd65b787a087e709b43aa86830cf90fae39f874306f10f96130819b04a10f5e353871a87ab063c12a43d3910e269a1e8c9af192226b21e6cb6b129a269a1e5c6cb06ed0f265c58b4115b62e7a1e3c80910222f5a1e2c91f191e248a1e1cbcb1662327459643b7949e294411c4399925e24a41234397835a05c4125439596d62f2a1c7c523125e23821c2c3b1070712ec2404381942e28845eb4379936e0de21bfc37106b2) (ReplayFast.packedGroup 6 0x9c5e4802b01d6011429f883102661ca434f871d08ba10b2099c025007e04fc01380330062100c25e80350006096c22b8027005e00940118003006a00cc01f802b01d6011409f84030266200c40a824d0ece12f45e4825b001a106c2a3853f1062117427686a50472102220dc5b50b2615a4231897106ad04ce25e8133098904fe574825b027e0094011802b01d600fc022856b076e1aac5b688310006003c54f8aa703a2132c442858d047213ac123867f0795087651485a683cf389471d41659cea087473b413f805e00d40128023005603ac01f8045006612f401380310b5e1314001825b027e100c22b413f804a008c01580eb007e0114001825b145a127a099c4a30b0216645b78a2d135903ee435824681f32dac4b380ef910e021e4d88c651355011607c8bc0807f03ac0188033005e00ac01a8003004e008c012825b007e2f2c2c18a0d099a12ac022855509fe14340d4868b0d1e1b342ac8bc90932066c1d2848716f6021c23888310afe076c0f385990f45021e5bd850d09fe2f042c282910b621e8c09d8239081101162b680451796160c5068471094620c451984cd095616640438133083603ec5e5847101de117c5e440fb8a9a1eac3d0814f16f6091c2a989af09320e7c18e8488808b15b45e584cd141a2f0407d8bcb0b0612ac022858308ad01165e585830c0e11cc3048835008a28bc2ee814f0286059411c813f07a117765e585830a12091c435441b82661aac5bb87a1028204c420d8246810f128c2848a2f10be021c2edc141048d11ce2848045145e11ca2b6ca2f0b0a14fc23e82f30859157e5e483b108b6152a20dc2390d4e05d420d856c82d32bb42164133826605a411c44e9874a11a223ec88915d211aa239c85f0abe021a144cbc9076211742a541c39362319c4d740879106070c4d74045894611f4303403f807e0a240188035004e009412d808710621664022408784b60a2401f869f16de00940138035006200ac01180eb178203ec41a80450b2e021c201847309d115ae41885930eca13da2aac7290d9619fc37744e9876e22245748aaa88e7142c0de8803102a1ea43b3824c810f2dbc34f802704b60edc04384eb110e106c54f408796de1a7c12d800f0f5206ac0de83cb010d106e576842c810f139c4438238808b2dbc34f87a10f46106c3b2876709d606ac0de824d102a12ac201888709cd00fe144803f04b6000c51988310b3213a201fc28901d600ac00180270046009412d8bc101f620d401f8add08062f24217843107562bb43558b6d154e2a7c0e882470b2215ac1fa403f851200fc018802700560094011803501d6096c00180330bb62f0407d8835008a003c51784e90b22165c123839910fa0e3428788a309d608e436586a5010e0b6437283ca810f20d451784e90b220e64123887d179215541c6850f1146165c11c8389010e12ac3428687073a11cc217844104f62f5420784a107ba21bc2848a0c8ad7221c27544fd8ad6118a0a7c14f0296181a274c5dd09fa13a22aac4cb0b2e15522efc42317a913265b683b71546323c553417782ee13222eecb6f07f626b44d382471106054c27587a68bb72f0414580fa8b6313fc28687a88b5b1b4c2d5c6850cf9169e41c8560885b10b45e445a38c2e1894305442d885a310c21845519792116c2a342d788ca0b5a2a5c42d1791139e5b583b715450f56824827d20950a260128027006216bc075802b006a008c12d83d500061614519828909ce100c2d644e78d9a06a42d68bc90b562bc42a342898512100c24f4289979228cc29f849f09ce1ca427f839d0ab2144414182890e39139e519849f179215442738af10a8d139e519849f179214fc2d143d5804e0094273854b102a16a41ea454b804a008c01580eb0b0a28cc01880350006009c12d849f179216c414282830512152c2c785a7073a14422d3c403146614fc2d385a28b63009c01284e70ab116be40188150b520f522a8c1410aa203bc2ac45ab8a7e28cc41585b90b56168a2d6ca33093d16ae0a081490c8916a6613824c8b4f1ca427f871c8b470e74123887d08d60bcc216449f893e16542aa458597820a1407d44e7805e00d42c284e7141916160158025004603ac5e0828501f5100e2018bc88abf050c1234555893e2ba44448b6b076e119c55486a70d42137c4d8846d828e11b2277d01920362b0c5628246880322245b5840089b303ec5e044cd90061362205c24710d6265209eca2307a103ae09e8031004e00ac0128023006a167407580330006096c2c2813d01d600c401980350006009c012825b0816160c0128023005603ac07a853f004e00cc018825b000600bc01a813d08162f242018add085e0eac56d8ad10b3a12f42d18bcb0b3a1554325864d0abe13342ce8623093d133626684ee8b4715645fa8289145a13c22c2c5850b062f245e5840309aa132a2c2c4bd08ad1356418883505a1115e28485790ae610244358457048e08e439486cb0ddd115e284857908ad03d65e08bf501e9133651a8bd7144e2f2c1ab895d1672130e5968c851665102e205859d0ab22fd45e0853f145a0a2427844578ae6102443582390cfe091a205c4bd0b0907c61ad8c3b06ad04f60128023004e00bc01a802b01d6102c25e845703e220d42ce825b027a2f2426a840309962f2a09ec02700560094011802f006a))) (q (ReplayFast.packedGroup 6 0x3b22188c337062219e475c43118cd23b1a17cc33505f219e475b42f98cd23b12178c33305e219e475a42f18cd23b0a173c2e7065a02946e0832485cf0a5c6f842c5858a0cac19183111b790b1614b8dee854b0be432882a505e20b14173866a897f40fc575904088e3293434487550cf910de4dc89b508e20de2218c4bf0be101965e48431086e05cc03245e784ca01fc2f345b784be04ac0ef456f800222b4442885c8ad309942b785688b4f1ca4316406384ca019c03143938b6e0e4c2d345b793b60d722d5c72d0c5d0276132809d00fe018a093c217024e17bc2f6456384b616da2b0c26d0b5508762df814e8013002410e45038002140a20bc39d082d118e1328462879700242b042bd850a0af21bbc26d06ed0e1613683ca83df0e145e540e583d607bc072855c89af182c63086108893093460c825086df0dbc140844909ad121e2438bca81eb03d4022427194a2158a04dc27101351bf62438bca890312045e5448989122f2a003c00710911bee000885c8df309fc5c446f7800a228237ac28109ad16ce13885b2854f000415345578006155a373c2791485046e136811a873709e41cd46c984ea1b22372c26500c51b7e12d802c886b10d45e4442f885e2f2236ec431179119f6136867c853b001c14e46db886e2f22363c281173d1b165968bca8d8700245d346c196522f2a35fcb3317951a3e5978bca8c872cac5e540f381e62f02078c0f11781120e2418bca8c7f18fc5e0463984ca15a2271c64317810c5e31c8bc085f7002427142b984da1d5c33e86a481cb325447040a5862e02946ce80dd1b2636546cf864f178235fc6c18d6d0572354c05e8d54814b1a3c17d8d7f1afa039417d8d7d0d1e029415c8d6f1aae0be432882a505e20b1433582e719ca2fa467340e59ad235b407282b8814b354c0528d548d7b063c35dc28504ad00be7c7802f1f211ae616583cc8d6f02e405a823686eb0dd44fc835a8d6b22241e646b3972e0d5a358ce1f0e623882356c3a9046d1a6600484e281ef03dc5e0451384b6229c29e851285ab1ca416a461386a2184c39682468d2f27444eb8bd68d2b10d45e4466b8cd633e217dc2fb1b0d00d601a90648d2300d4831468f85f63622152c2a51a4919463288d348c7702fc0cc863a83c3077460781e085fb3ce417e8f3a8c770994187863a8d0f39d43db8e768d033e3c4de8f908cf701fc5118bc08cf33ac41488eae8cef3a0c73a8e77185919d679c89311e7519ce1ab8bfd06bd19c61be848a8cdf15ec507862b873218ac123466d8176095a30acb4116762f5a2f0c2bb09520f6a208c9b9136a2f5a1c1c94d12a20c1e1c18bca86070adc20883de85ef0d8c1c3835e858f058412f8252857f16641fa4291852220dc5e042a384ce0932150c1af035a08da14dc5990c710a66355871a851b058412640db825a117a067c25b0a25033635187b10f49002e14c866d051a0a6c15a8dc905420c0c17b800b019a0a8c15f8da51b26369c6a982c7019e35546ca85e11a45033e6948d41019e35546a98d951b2634c469980db0c2a2f02067cd4f1a7635346b18d75019e362a17bc2f71aba0c1c06e8d7086070c1c06e83031aea36340058da68cdb0a5c6fa42999c12381c33682991bed19b615a8dc5064e0cbc18fc2971be50ad618f866d05f6363415a83031aed19b66d182fb1b0e35f46bf8da11b2a30246c942fb856a35cc6b882c705730a7c6ac42b5853e0bdc6af429f85f619b433782b5057219ac14f466f854a349a336c6511a6d19ae67a854119ed19a675e80071d7d199e77b80051df119963328bc11f920e4c7e546659f9228cc7e5449ba06a111c81b4035806a418424d905e806b00d45e5465da1020a048414305a1120024845430385ee358c1828651054634fa17bc3030cba0a9417b465d8ca234ea32bcee911163baa32ac6ab10461ea2329ce75046239da328cd310b3a34ca320cd931b2a18f6331865d048d113e3558823089d18ee03580628c5f147c379462d8d421c82315c86b11c918a646f88e50a46072c1234627941628145eb46239266188a312d019083a406a311c939048d16de2db85190a2516d62da85b70471188638f8613025e091a30fc98b1932264a309c71b03061c7a302cbcb1652326459845ff9792116c21b4485890a2f2a2a3cbc10c7a151c2fcc649048d17de05d838d06b517d605d835a8be710f42248bd48be322244d845ef97e6077a2f6c217024e07820d1c1a302e20a1412545e78326018a2f2c0a31781178e22283a707b517761ee80ab8822104c12140a7814e02ac11b444b877e0ef411b443f887e112c5ea45a794662f022b6c87313f225545a1898c8a9b264464589928a8f2f0431e81430c71143624b83a5091513fe4d8846d134d13b610c824289b7196c5eb449fa0322ad480d447393aa276412344718e722f5a22fc1db17de077a223c4471791115e2178bc888670eac217441b848e00141a7414f8ae6182209fc7450e862f5a099c96f086503ae4548238807f1a9c11c4035a0be41845a440338732091c42f88e280631c8c62c8720805f27344e3824680571f045eb4027956e2af45eb4025829e136c0a081430c0d008e0188033005e00ac01a8003004e008c012825b01d600fc02281331796160c23884bd08ad04ce013813f179204cc1ce85108267008c01f813f004a) (q (ReplayFast.packedGroup 6 0x264249cc12b07c106163d381850f4105364ca814d131924d643186fa926709ec147840c921f243c5718923882226c248fc197033208da48cc91f191a2482489c52315ba21e247ac683047105561338155049d103e76c88751db51036207840c84d726c40a389a684bb09ac12e8bd491e319fc33e48ef96de166415f81850f4d1ed608987228f5f1ebc3da48db848e18ac43588d998ae238a403c7b1100d235e33e823891a7234c5e048d5848e0de443e89b291a70a2c07847b58f6a2f5a464cf871f3923062cb8238917f0e345e048bd851622ee0b5824a9173116c36d42cb85960a9a450c87d136207b4492489d913a0de44d64479850a11e244fc399048e21f4492489d98ce164442e489b86da0d621c7cad7071d226663786ec912f40448104895871a19ca449c6650bde1414382831f0ace0cba206c40d17a922463d98246911f1b2c3678238911b394c73446ad8d5a2f22314c92f012a025c2878537123e2bc436d8add0c5121e646f8c8711c121de2ba863890df2f2422e882e90db14fc23e4867978216644d683fb096a18fa430c7b30b221e9a42dcbc1145a216a42ec379048e21f44d8485b9782166429f83169023148446f88110242317c30748598ae218e242bc0af06da0d7242ac24b182a0942429c52311be04bc37645178a2e033a428c69f0f621ea20dec1bd03161ea2427c8dd023a2392426c37b06f215ec205484b86f2091c435899290932f240b088479792111422b48459782191c2c7863e90872f2c0cd8841893a120a41fc87316a62632414c829179120f62928ad711b920ee22a8438906f283429288358afa203c304482f979205ac2a5482982d611942a5482184ba09dc128481f8d5616645bb87a09037200c3de481182420474305480b95d61b72403c6a30f511fb63ff87bd8d9a1fea3c5c3990f7a1e2a3efcae905311f6e28d80ce8faf1b6436b82388fa7057411b47d195c61cbc38f47cf8506095a3e6c91b123e073431047cb8daa1b4c11c47c98a3a033a2b0c6d30ac11f162bc86470c191f06123839910fe24923dcca47149208e23dbc8650df51e7e22186ac8f3b16343d987ab18ee1e9a3cdc8630add1e665588ab3048d161e2c385688d5b10bc60d86da88a30e9c35643d98256114415d85e118820f623cbc2af054d0eee15982a687730eec1dc82368f2b110c2194793807205b436f47918b9218e23c7ca4b149a08e23c5c4cf0f720e623c3ca4b0f0b220c37d45ff838a071c54f43c988862f241ce85fe850327f4140881107911e0e7fb900e8f033fdc80543339fd63efc199477f9f2a3ea23bdcf6b1f091de67b58f7e8e173cfc7aa47019e2a3ca2334cf151e5d199e33486668dff39ec74746899cf63a5233cc62d1cc919ae7278e648cbb393c7354329865238ea32bcdfb1c290a5e14b8e0e866337ec707432385e21c047a042f185e219e479542f18cae0bc419183311dc1195e32b8f1685e3197417886ff1d4d197632886891d211946317866b1cf918be316865d1ccd18b631686511ca118b6194862f1c7916b60008885124a230c42e432986420ca47134321852e0c84708429786120a5c6fe402d84b6013c016451592d215c413287590b2a145227ec2650b1213f224dc26d149a1da42d643d590220a045058adb16a22e7a14fc29f0e150b1614f8d83058a18b46cd4309853e0c2424d8d84806b0f5401a470787aa1c1a332c6650e0d1dde80a90268eeb405c8124773a02a40923b8cff320091dbe7f990028edb3ed419b47679f163e8a3b0cf8d1f411d5e7c58fa08e7f3d847bc473b9e6a3d2a39ccf371e951cde79a8f4c8e6b3cdc7a64733865a3c82167ce9b059d1c6674e82ce8e2f39cc74347159ce23a1a388ce731d111c3e7238e5a8017002c719470d801638c2385cd8306110a7e385829f1ab51c2e6ab8d6e860b41e4182432fa0ee0c12193d07920f90c7e83b907c814b029470c42e7814a385a005c0a50016387215ac2e71bfd0296385831f065e0c9c05282b51b8d1c2e1738e048e130b9c7004305a0f60c12282d06d0a0900d682e80348e0f416c01a4691a0b21a42382d0570d210f5681983d48ccb40c41ea45efa05a17ba2f6d02b0bd90cde7e38336866b3f1419a45a59f8616943328fd08b4b16947ef47019e4e19e632b8f12865b3b9c196432b9dca0caa192cee30649199e76f83228caf0cc433c86671dba195c77646678cce3bea33ccf051e0d0b3e75682ce86233aac18842f99d520be2334cea505e10cc637f83310cd23a8c33c8eb28cd319a476046ff9d1a1a2673c866b9cc6197672686519c7218be71183299c1a0c8614b8df88613366416242978c5a0a5c19483211b76365c1844297852e37b2316cd810937355c6b542a599ce0a9219ccce505490c1619c83050cba421a182c305211d0ce619c849b0cba421224dc30521190f561ea9047093640f21eac3d520a117be2f79045093640ea2f7c3d5209d17b62f69043093640e22f6c3d520990cde19b86651fa90cde2d28fe2866b0cd43328fd2866b16947f04333866619947e743338b4a3f72196c32d0666195c77a43338cce3c0a196cf051e1d0cae195832d0cae3bca196c6671e010cae7828f0c864b0c9419586571de10cae3338efe864b3c14785432386460c9432b8eee864b199c77e43239e0a3c22167c2cf064619e475d43238cd2) (ReplayFast.packedGroup 6 0x287c5e080bb06b92dfe5a3868e96fb2dbc3474b7387660ed411b4b7188aa11845a64b6988960a9a5b3cb4317952d963c786c496c7171c5b0c8230ebe206a5afcbcb129a2dac4e54b5d97922d6e221842e96b30ecc4ef4b579f620cd25aac34b047207144d84b51929e16541e84b4d84c609645ea47cd90461f325a4c94d16de26b25a0c0c1046d2cf64a68bca967702bc06c4b3783a2091a599c72d0e412b2e02780448e4b047c08887248d371a6c47849bd834e26f21d7cb470e9a2b2a1d6c3ad075e08da57fc57515fd2cc61c68360965f02fc3724527978203dc5f5804482af149c3b74037813e055c01b4057978203dc5f684d880a7014c02b81dc965b22b44578b2696573e6402fca851f5a169202ec05d00c2077202cc05900be0772594c60d18a6183a4d2c72d13492c9e3ae875b04712c8e6ca8d93021229545e049319e7224c479d477f9e7230e479d43338efe0cca075c8ab01d51f0e4fd89f48f4f16443e187a58f4e31cc3d248598e96165c42c4b2197820a1407b415f8b8215c43a58afe82b7056c0af823680b7076402d81de962f397c3438e691cfd292e2928a4a89db085c2764b15861a12742454b13815e1122587c7290d3e1c8a586cbcb097606542434b0b8c7e061443343f58b2e1d941fa4b0592be258c11c4aff92c6165c31c403982e6003401c80a69177110445d46779d0a19dc72f8e6895f7094c5fd824a8a9f153c5e04af9901e2bca053c237014e1b7a57bc53d15eb1b3c28c80ce927b0a7c49e82468a271b3c2894af393fe149430545638d9e158a2efd019203618942ef4a95876e2a52557c42504862b0c5574af189823ffa576c579048d17662ec85d7047107360e6850e95bb03c45fc80f295a716744d34acd943e269a565cb6f16692b262b9886904712b1e41287a095472aa463a8aa2927724ec2b44ab7900215f43044ab5824a0762557c003048d2ab62ce844e953b221c37d426f84de076254dcae905c517c650f85f0953308e41db888711521bea54bc2910f5110162928404952b2dac59a405585a201540784a8f8bb204ca544c6751e8507b6472884f03da091a51bcb6d0d81285e05789d8907710ec41d45f98c8e17e2080c10102062f52509c82b0fd9167e5e584970b3d13e65e58b6d09f1263e24c89bc91270cfc44d47b78f1e1eda3b6cb47142d1c2643a870d0df5199e509898e897f12fc4494527946e1db2199c527146e0cca2f6c4bf0bd9169651b85a486730ce43844651881e199a192c40f06490a9619c82a50ca23a52195c40f06551cce207873285cf0ce417342b586720ad2052c33901490bc619c840f054a0bc233cc339054a19e2317c339054a18ba191c2a50672103c1918f54852f0a9419c8296950f0a9419c86511d1d0ca619c82a506510c8619c82a506410c2619c82a50611037619c82a501b918b619c82a50c5a39aa387c00b0e1d199625f8664806b12fc01a4707897e1c1a2f7c4bf0bdd1dc629387708edf149c3b74335946e0cd219bca371f6e0cda542c5271fdd13062938ff085f716fc2e18238852b130422c8391052a0bea09cc13902352a0e11c895b10c62632540c17102e608da533cbc1013214cc2a345ab8b56147c3968a6694ff091c3cc887f154929f63ad875d10461aac2ff82390fae03a414c4a7b910a24d253bc98f190e26424adc95912b608e253acb6d13972d0c4e54a739782028c07b4a698de6299e63886ec94cb39d41178e7694c72f2c3af8b6f0d81297e5b78a598b2226aa224c2610891295e5b686ab0f5129566ca864f1b25294e6a985bd1aa9292e40786ea94870a140508250948310bc62386dc947f287c4fa4a3d85fa3cb47888f18947712640cd845e94731e8c63f87a08e1b228c45382388b9728bc50f81f080170ce43868a391c1606342e5800a94730b9c005418d831a37da293cbc91fca0eac7f343399b6e04b46dc42a5854a149c19c4a379f7628547dc45cb856a02922c9c5cb0b2618e20aac0a10516055251ac0a102be2892519c16110f7116c21c45cf8b9e14e43e44047808e008c36f485f90be21ec37d41d183a22a9a514c5cb0b9e08e2512c04f006d072e0f481cb136107360f681cd136100de01b86de8c7f18fc08883169433192c3268bd6942f21d42be898c942731844ca4a1191122aaa504c16b14070a2c2ac4a0195ae1a4c25549fd8566277a4fbc8df03aa23724efc2c9054d0476090811d0c0d13c65e0859909e1277639486a10e3907460e88a9e93b7123424549d984ce058412749d7979205844eac445085d2746394869f0e492736394869f05b1236e1cc88da9397291436249c996da201a46cc8d911c9271e5b5899a938b24bc48949c38b321eb24dec4bb09150b4e394868b05a6315c37949af83ca077245dc43b17a90a0e14188ba934b1ca412348a1934e22844d88147048d268e5b789a18b32269a162d021204614a4803900c853f39d43df8e7681bb0a7c06e82c4933f0e6443c499d9e323cb20c6ce1f031a38824cdc379010e0f44440858f048d26663508aa7036e1c8a4c0c9bb0b1e26b24bbcffb201925c63e1824692db0c7c19747b585321aac3da473d9c3e1cf471049659c96394a0dac69f0e4606d43d5495d8d3e1ea40da8722928f126424549458a7a08e249ece750f8639da239cf8f08e63e4249dc147028226420a5c1530296)))) (q (q (ReplayFast.packedGroup 6 0x14122b3cc550acd32ee45f8f58997332947214cb7994a38fa65ac8bf1eb920fe506883e823b047448e41d5823a0de412381d5132532ce17d885899632224554404380861b7a614cbcb091230a42414caf96f201ba601cbc1071a0d5a552c35918060d7a448c38d01760d5a091c6a115662a9205cc7b1112100ee091811a805b00ec05c802c86471adc1ab42f1994a22fc05e82f10e161dfc1914cad82ca397a655ce811c9619aa113c22717a91a2634482f89953148c123477f8efe3c9262ad06716f241a245fcf4f12a23d4233bce6f0ced18463068c550c2108be2e985b9117e07c2115c22f0456090a653c86b1315329671a819d1c6d327e5e58497061a120a5f8c3ab17e13116057837106b1167e5e5830d0b3d303e5e58c4509010f7e1f18c0f07bd327627681e0809301241214c9b8a2613ea64ccaf1202122b645688af04711f4e0b187d28dff1bfc3284c9582f208e257bc5c5115e2bda649c451150210ba648c28501762152647c28502c2099c050825699170e9424c8938839f073c0fa8aa29913220455181f5010d321e1c680a306b5320e22386dc98ff2f241d2879e960b08e458286fa98fb0c741ab4c798b3a03c2529c9ff142a0d7a190c0bd178235f452a832086130c2405ecd531aaa294c05e8bc098ef14fc516892698eb2a14798498b941a15f44c5433b888e0cea49cc4451271311662284848ea31d3c3a8823898e304a40ed43098612037452a8d7e98df0d6c1ab8a0f12d62652630cbc9074a21222e7c8ab0b9d317e5e48443074a1b6a62dc161089a1b72564c6671592153262bc2910fc21562459c8b3116e1822552caa519222a9a628c16702da0df2627c38706ce0d6a0aec16302ba0df240fc831103d0a3612f819b05190c0e15b8303181e0f8a626c54100891f6e2e287da98970be473f8e928b4b15f462042f98b4a0be2328c5a50ca10c462d283108e33169438c42cf8b4a0b3a178c5a505e10c8e2d28322988f125c1cf83e298832d1c4c649f58b7627fc4fa4c3f8172013436f485b817616f442d44718d4a11c261ec4470a4a27da61cca0d0a4a182261bcbcb168e2534362446588ca10b261ac12b04be247c03581d898632f2c5cb89610d8130be2dc88010ff530b6094841307c1259674186770d0e259254bc24f0b522a5a615c3990c56148c43c4c25895207621d5c3ab17912cce29b8b3298472ddc2cb806e984306d4633895c983f21f44db81c2927f3ce449f8f3a90b7216c4188bc0983322bc29e891a982b2a7c64f8aa087db401c1f64c13802e00441be4c11937605044d64c0d90621aac3d64781a03a407c24f8ff50f01302680c901b158a2aba603c29107e9301637986f198ae1bc25ffc0990166212a4c0c98110b92ff63fe880517ad2fee353846691d714dc396871e8c4323ac3104bf9842a036a1c0c72b0e5e0e02509cb970ea6284a06cc06d01b12fde260833097eb0de45d5859107a12fce10b81de97e31b4422b43178b2a0c5a5f7c8150522094a5f6c37b0af22eaa5efcaed06f52eb64db8bac8437022c04786cb0d0a1a945ef4215843608545ea47598b1615a23aac7550eb208e25f5c68b0f621ca43644be98522208c1f24ba38d5219f23e2cba318a61f125f3c86b139e264a32cc6590cbe13ba5f2cbc1071a013c36f80c705a1169675088151d3d02962d280a517c6384a052c0a51c592f8e70f8e21183e382a557d019155e406a5f0c5c30fb52f7e3c788d697bb0c3444d4059906201625edc25f0176058435e4bd9823e091a5e9caeb0a952f4605781f080f3076403c81da979f2bac22d8aa6961716645854bcd852215644124bc78b3218fa5e2c36106e60d9c5ea4a259156145a45cc3b1117126a60b18a2489d313a45e546398b92173411c409b8ae618e2037c9a7192e26a202eca2f145a0d5c02cc0bb1781014e12184ed00de016402e805301352f0e0b58256977f0a841d6811a977b02bc13385a98b52093a5ddc38d03e12ee612f891f04992ede5b6874d100e22443d44ba58a7e2e925dac5b90ff52ece4b383d293831a047cc45079382141a5d8c7290d1a1bc25d7c07103b12eb6438866697570de4123888113612ea613080af04992e9e1b4835e974b20c414c4ba38af2191c3074ba1978228b42784b9f817628225cec5190c212e6e73a822b1ced1c5e1268c0104a51c4638b87111cea39dc7368c2d1cbd2e664fc895513e9052630581490c111dc6130819b04ad1afe5e5864319061afa3b7cb97049913065e08d7d14a6037219bc33709810c9619b876e85f30be419242e785ce38b22d2c0a51c5d13062608770881f1304800432d8b4a3e547d7432b8656103c1968f2297130cac78f4a8586563c722d2c5a515090cd67d98334968302fc5a045bd817a16f45e045d5817a17545e045d3817a174c5e047b781221eda51bcbcb033a28da53dc261123e09423e7c261015e05ac3e749fd861627f21d7c94d075d140e52788810a05173e36785ce94cf025c5334a25813e289253ac8a314f5272e4e58bca92a729d45e5478792ce1e1a3cdc9530f351e7e3cf8bc8806f013401b45638a72158a289c51d0a252abe2138aae970f1d3c34186d30cf90f261e48bc88caf0ce432b44638ae6165c231407d978201f407b4aff8e962bfa5c2c291050a28e25c1cb6b0d7d03ce5e08045180203ca5c0ca2f145a) (q (ReplayFast.packedGroup 6 0x2dac5bd84289ac322a427d4d5f8d3e1ea269dc7990f722a9a682c5791a0930062bc89bb132d0a360b0828d180234ea6aec7d7047214f4411829890d321a454e4d5b8e8e02e43c44cb1895a2d0c241432f96d632c218fc31f065d2cde3558b369ab31a845504d5792021c6a58bc7ab18ce214255bcb171331146e506851b156d31266468a589083210462484289aab31242414d5381ba0cc26a8cf311a9f3d1c65b4d4d861a352e1b48aa4860f0df41834429861a10a2684c49d00e20772248c491020133462588d088c47188c6684c2f8e8e30ba6a4cbc10a7e20c45d04d479e2233b259bcb771112305232ece4b1ca6197459b4d459f123e72373c6270dcd33b633486751899159e80e8566961b0e7c24c8b0c8ca3392c31786ff195a1942668c6610dcd318e6318992996b12c42488486986b02c404a8bde8ca716fc67642279cea39dc329822697cb14cc38f40ad815a2f925dfc01700262efa5f3c015001a30d2502c19b17511c665028be68437024c3b1821a80730044007803886571c6419542cf859e0caa399c7190e6514161678732864f1414193431f8a0a0c7a39fccb50e7d32e665a8f74996f32d47b942e785ce32e2052c0a519710c4674c8310992738ac65b4c6f83e231ba487caef122a243a647cc931791300e2e98c028137253c04d4c5b948e33423c2c94b0f0908be2e3822e987b069c6474bff98b62f22524c0b717fd22e645c8bc89427110c61e49fd8ba2284a3edc46517911c2604880930e111ede04687b68f9f063c3e7459392ae164a1f6c3ed200d1d6e45587da8d371b2c34d43a1874227f2210c75b14921aa42b0441f883e10841a74d4393f228fa3aec75d0b2e208c20c45178a5e145a04ec067013918f63038bff0c79330e661901a9a83012c08782d0958f16645634d3f8932120a543cf9d1ef63e1a161c2c3054d179e03585e690ef165c43b4651950e194268fcd1f203128e65bb882314711fee41187470ff52aee73f868889b7406480d8ac1203613bc32c8abb09b534c61bc87991a62091a632cbc10132319217cc30d05bd02f605e82f88cdb069c142866c9a7b17042e282389a77097c0cd82529a73063c64844e3978217e42718546924f24bc29b8926951b406c2778a8d14b134de0db8aa0835b06b41be8672946320e45184d059376264a535c1e70cb925b60588d048bdb17bc2f6896c884f29ac2134d35834e3242699c5950a9d34c644088710ded34be5bb8599106228e63558a3899773d1465d44c18d0e39fa0aac4c1061205546b446919b2a043c6c94567806a17b42828691064e159c1824c0b87c6302c1ee4d2d895a125c4c6471d90d624a44714111823e044438e415b82b6093253fc0b7013202cc53f4d2b881e404262acf391e7624fc62a4a199572286208bc1170c112a265448cba854702bc1514d299e5a3132693c27b123e095a59bcb3702ca39fa692ce970621348e0cd871687db0fb41f883de9a4338a465b45938aea164a626cf43197516262ce8c4c8ad316242b4419f833e068411b45938e96164a4edca0d13b5347e212901a9a3b079c72a4d1b83ce19aa68ccf4319763dba66acb4319a933363da889699573334002893c966f395472f8b171cd232aa536cf831655266674982f8928f079c72a8e68875b0eb44a3489793322cda25fc77315e2225c25f442794da2652212c425084e090a501c0bb1405276e1cc89da9a2f148446f4d1586f2227c1238399191a344e43586f69a23208c4e64d0f90e62d0c0a64d0d8e521a343774793809a027c3c946bd8142098435e4057869e015a512c52f14492e1e3538b869a17161c11c42fd85fa3c4237ac84b18c621321b9c3730de9342624886fc854b1c041524d0790c62a723a4c7490e9608e2682c09506f2163c09e4d03945e0dd2680c9bb14ed2b7656e8bc080ef092c03b824c99ff31cc38f4ac391022b0a67ec11f0c0d28de0cd8a3699f7049408d4cf9850a02ec1254cf78a3e192426b4cf58d4a19f24c0ca2d1301184e16a82470a66184a561cac3154133ce440808699e302ec45e4cef8bf2135a52cc9bb14b133b63ae809a99d702ec23c4cd98e5a147c376460d9c16336208bc1170c1933a60ce875f04be09321b2c38906ca0d6a673ca1513f60d6204dc5970135336614b8cd899cb0de4671c5790a99300e2dc85c7180533864a4889c99bf28544fd835a8f0b21a43c2483f8afa20fa66ec59500dd336e060891e92db00d4348896c99b31ac40f34a3194621b0a66bc14d07313356439898c99a7046c0f181de99a321a444286fa999f2eb45ef4ccd9cea08ac73b4c658bf2299c29984e398ca138a665c52f0471332608c871e998f044408f871e90832f2c186884093b721e4290862a8967283454140438966276a011c02300853316088860699872aec5608bd69983171428d8608997f3dc47c1405d943e017265ec88b054d3296561824698ab24dc123496d8a0a159c4b6429d8c9e0a7245fc59916ee01ba3c0d007201a1e02382c7050acd12365e5848d09661bf2385c4ad16860f6a25fcc55097d0a9645f870a817b02f465282a48e7f22fc39f44c7917e131a33cc0bd194a19e2317c0bd194a18ba14bc0bd052d2a1e05e8ca5150d0ca605e8ca50651037605e80dc83cf32940f3462d994a02f4316470f994a1c3a005cca50016391c72e450598aa) (ReplayFast.packedGroup 6 0x30d66688bca8b4b16945e44c2f904a30ba5dfccb5179525660598c34926f252c68345a1801e2efa240cbcb0b421202261c4c317950dde36b83768f571eac3d44633852218ca363cadb0d8d064e4ac8936813b064c04e4b0d961a2f2a329c94f0ca50e4e50a839297072e0c5e54e0f8f32091c4408aa2982f2f242a58c170db518664d38c890b2a186430b8e0e9c2f385c5e5436f88861b6a131c26306dd385e27584f8866b0cd47cc86809c2b200c6f44e118466094a707c88f134a0d42706cbc90886323a669c725048d08ce119823f19a5072e0e5824693432ddc4d049c193820cd2704c68d0551381e4d282d89c0b2a042a54e038d4e1c82321c643179538065b589b09bff0e9c5ae4dfd902a200c128462d871a18b26fdc92f0aad10361b58363081937e65178a2d0bca0d726fac4bb162937ce1488a169be31a0c5254bc384c22f0a6f7c2b307b9182e29288130c15077e0ca821503bd37b65bb859100dd298e5318bca9bd7200c36685aa9bd31b345d84de797962e5c4b08a6396fa3284531478f8f1e2f2a6f2cbc908860e943564b6996d208da6f1ca1f16d622244b0826a9ad72f2c5b68d6a824f063c12f81269bc3111c2174ddf8da210ba5d7c261093a066c5d74ddd836e06cc1544c5f95d6317a14fc679053e1bfa6edc5cf1bb309c411c4c7795d231da6ebcbcb0e9a2db41e14c1595d230521bbc76906ed37561bc89b0898313044cc4dd3943e070a6e8c57f00e2101226ccad309b1017e7cd805e9b9f05244d243d394460f4a54cc5a706f112d608b84b485ff0bfc10a456f8a82246a099c3b7047204cc2b747af92c22a6232ec7af0cb920b640c882d08213736575845b0d4e2a7a6e5c6a711ad178e09585e2973322945cc4943972e30a24a0c8a518550b364a18941059925967298e6f12c92cde5748b369b9308e451487c89b8f16f41ab46b7945e288c1ae462d978208dc35b804f00a9130618483391c26348472a862d098202f26e2cbc902b211142d24dc38d9a0b4a6e0c36d18cd36fe5e58499073e120a477c82511dd30065068c009b7b05040a38a768f0b1c343c24cc3998640626d3ca2d0b1e26ca657c3ab074a1b12137c06704dd32b661f82369863283410e486f97920e7443747bb8f761e2a152cf1105491bc629686cd18622ff43784c318d9a14b46d3433d801a0cf403586e4935b288c4d646338b3a18cc0784a4397962dac61846f9911232ba344c889145a246a2c6cb6d0b1a1eb232ec6150df1079e130818f148502f618483391c26348419881e70cba392c31780bd195a1a22519c44d146536ee517838d108936e654086bc9b6f148c53449438f5e250c1664db5941a149430344138252104c1ee4d43914a350a6d9c16b0db936c607589f4987315cc61c43279056206a139c44104e60c9a137c12b04dd071e50685251b62218c0e34db18b7e200c3e582fb02ea1baa0e3c1c711b936865e583b71b41356e1db8ba28dbf1a2c6ad4699871612e434c44a7813e1b7a191c37d06450dbe253836e965320943af8bb4948f131c3ab49a98ae62ca2433c37106fa319a31fc63f10cd0c062768301042920164d482368d8f20143634727934a1c9a434ca4710d136be4d286ec88df154c2374dad8e5a1bba6d5c16b0fb506060c086ee9b532d1c4264da797fa1bca2bccc390a4a2bcc2bc81a90dda27dc5ec4b7f93722dfa52ccb7714b1369622386da99e70de4679824699df16e440181a9100633ba6d1cbcb0ea62d1c3214da196d618126cfca0d0a4a14225dac80317692df65e5875f16f9367622f81db0afe30e26cdc16b087136266cb86ec8d8f282c3634b7f936a0de42918d8895ff2f2c3a98b7e8d8f2e3459f86c68baf175c57f46f98df22f5a6ccc57d0809365e22386da98c721341bc8c629b2311140d4493f82da24fa2b0c67d0ac204b41f047418e8210426c7c44b08713636081839a9b1740a42f74d89827e1bb2031c1a100c5361e2ca89a6953b0edc54e474581421d1256ccad90db5328e34e88f086470e34191493f82ce08da3a2c16b05161dc2373c3a50db504be3a2813f023e04bc20886e6926f293c53a46438d1e328c32147379e4a1cec39b8f391e7624fc7988937150a24f46c2ce7f062135465428d509b071484324860a8a37170c28d4d7b80b6090a64bc3091af52f0e48f8bc28547099c15180af033a2a5a4c5cc97131536067a3873e8ca31bfc34386508cf3194433c86870dfd35ee32b8d2091cf21cc4734d798d561ed40e8c7a103a21ea26bbc0a113b10a967928675054935d65b686ab09ee295c3da81d1828a07426b9c371154935c61b3838906b92156148805910a935be24c819b090526b62cc89ac98f331e45ef4d4b867e352a6b6c2910ab135ae3af86c4944328845ba88330d8531e64358666954f2f2c3a68c3683a32a9c0e881bd048d16961d3842e86e728342d24327894a0dca182c3270609084e4d68c8d1355061e0c38c79147101fe03f821292430e644904d678a7a0eda6b2c4ad168e30a2680c8230e8e2c5a471c10d11c52c560ca8b1490db28b44364be18a7a2f822bdc57b1a0107b60a681ed1329319604b8c649ac73e6419a429f853e1902633c0a316612ef60b08bbc96f72e2479849218a6e248258bc69f0f622c5a44fc399113e14dc48c48d78fae235a248c49509211eae63387aa8853))) (q (q (ReplayFast.packedGroup 6 0x2f741028b1d172e2e4c5c68a510ed209b41d286ad088a111c6518b7f010e38044d58bc1145e167429386b306b603241be8c51187d081657486a707ae28443918537036e081427f8437145e26ac1ad8a1501f53a6e57488eb1d330b5412344d985a228bc26c4e95895a391a35ac7fd16fd018e74a831b0ce628bc2e986b50b3a018a74bc0b1012a2fd274ac94d16d6174c39c859d0636018a636cc6d0b9218e43eb8b9880eb01d422f4e93888e14942844e9187322362085c10b08493a3e46f89f89abb2ba46ae403b8fa600ea746c1930471020e04183da9013202400340ef929603ba744cbcb129a2dbc2614a278ba22e5c51348e98126137c4744e878dda04b422383da8dd7026404a88230d561c9a020c52b00821baa742c5991446269a741c44502b21a52472c4470886239273fc0a1141138f65e5819b090d246e71e891a9cfb229444f4e7b8a4a05223cec747104a1e7273cc96b179538162ea85c7049532ee009800d067e0b7a2cdcae9089e295c5b686ab0f6a05144ae859b15552ff611c86830dd12b4e7028bc88e032f2c3a6894d12a5122e1d8848a857f313465d877f0e010a6e1b88c66845b25343b6422990621a9415f42259782288c14d4223845a08a411282230e562ff400346e5816a2b4c372470988ea04b433e823909be1c241f187c1895a125c261419f833e1bba1e2c399078a2ba429b87c082ab029417382b50672382c0aa8df69ce711444234d339a662f02738c3b717952ed63b4882b176939be5b784eb0d8139b64758c73166539ae40a87ff04a1041e17d8b6081d3041c074835087e71a941f94aff9796253457f4637863a253424146358c6a18dc38d4e678a66155a19ec53f06792f0e1458bc28f230dc464340fd8ed61e4206cc0fd01b1399670586b11cb5398e4b28d249cbb1af472f4dcf9b9e1bb20adc25f02b5052e1a2814b13492fee4dd8da695bb28541ac413397f604ca2b7cbc11cba15bc56e445988a611645ea466b80320084029460d8c1a19aa730c6af10461c6a60cc88716092b364448ae918311ce64448acc8e6b12641cf86fc83f71cd439c877f1e6107ce0f981fb01e12e965748ba486630c24198478b8ca631ea322c599067b28b4322402b925a24ac19e802b0f153976028838d15b906b61c681ac8f8725243e14e5b9c2634824d4c9fb0b8226a272ac3ab07622a8a728c89106320c8a727caeb13a539364b58961112139265228a428f7b208c3de4e4796d6253459a4bff82c202ec67445658bf21592143c277050e2f52276caeb17fd0c0e18184ec8ac30e9420a84430ac139167368e829c871a446554beb8d3e2faa694cf250cea34a2720ca1f11390a6e5e0883105351c9e36687269c7f1e6455543f187562bac1f88aa8926b14d449a4b8397062f2a71ec115124938ee5e4845b0a9538e62cc8a2307f538de12380b90b221eb271ac8250b3206126c3c4ad19dd270e4b18d86860f20944e142c3860e2f2a155c2ab058538ce5e587691485092605f8249018211445e44bf382522fca718c12d184930566ac86a1182a0f8a203ca0d080d38be52788850e1138b657584348d272b5c3498a4a90f7110c43d4ac78ebe2b1a715c6d31be138a61db8b8299eb149437542ad855a0b0a677cb7916de1bf23a0c94d12a2054a1f5c3eb0e810926057824901762f045e4842f1bc2275c22188030a4a30c45068d9f081221ac3e58cee96b72d6c5e44139824a04e263dc2390e1a1b624e9c6d10a951ba64478cf4833f31ec374405b824a005c0cf849900b505360a6899513a6091a713c7a9028a1e82712cbc902d61f6a711c12d025612aa607cb7916d6303a061c0af018620da710c91f175131a641b880f0afa31a46da46e79792110c3734a018a4a2802640c33f06d2320270fc72d0a5e1c824dfc881137e26c263bc5330e5a0d4234cc28708c21a622caca2d111209ac4d383990b2a1c3463b4d59958a3562039c19d034e207a024c073009126ce2c889bb136538765bb888915410f4e2cc8b7707a5107e20f81009c3708e44418b049c331a9441180b90f55093e1488823049d380e2238aeb086937e61bc887d1292374a240cb7916de1202610c4190b222ddc3558c210f6a091c3cc8881155535e65bb8d789beb086c11c435d87120d8c1ae4dcb86fa017249ac92f078900ee11b8451007522be3868934819f14f445785c50d9e14640674c8181762cc25d0c24b05222e825c1cb6b170632043604dc985220a2c3ef4dbd833a2bea6d9c3ab109136be29e847c989316444dd8b6f129a31245a44d55979635542424d5b8cb2330a69fc7d71c052f6626b814917b10ed65e483b50a9503ee4ca8dbd01f5309e1868dc0973314fc57483d6944f289c5cc4413985a30cc20941539a7e2f2a0a3c153028e1e8a60ec499033616da45bc39907891866135861885cf0b9c70f80a5056a37dc60e8e20830f06240c34743916a21ac45b8dae8ac31b4c2b0412f8e8604ba119cc2704652f0e0578bc29a8703ac6e44d278116372a63cca0d18f1341e12c8d26931f06544c7462d8c5a2f02668c3b11be932b60458d5a898324fc65643298652130254ecdab1791248604b892091d3024454e462191d218823ddca1f1bf10cf611187ba8343068419e4cb59b662f22193c5b9064d2f864a48d428db31b645f04877929e21da420c8411795) (ReplayFast.packedGroup 6 0x325e02e86e4835f06bc5404c93942a0d6a4d0ca2d134107de0fb89aa98e327fc2f346699e3619a2608c29104a114065b6850090cb0254608837a8f0f21943c34049941a3352014c04900520112636c45b0db531ae6c08c210e7d02a60548892987f1ac46a98d1a842f085c6384c339a9e2664610c77f1e59260e7b28982981b2bac36d4bfd82c2097c12b4613800a184a5f1c51f09892ed6148882b0495101e07584070471011e0b9804686df0e7422d836e8daf2b5c67a44718dae11c25d1c25319b615625ccc39d07bd2e265508d5919490c261848d2119262f8c1984b63945e0d6a5a9c0bb0516092a576ca1f0d392b965358c4b127e2b7e0b28a74852f2f046be8a55052d0636690818d01b92aa64a088db11ca39b2028c0510e350c06124825685ff0bfc18046978d2e2692500c80f14012a761988d1a92c7258c39c4a8f943e39f2542c319150233aa53ace5f1a3528fe41187a093c714944ff88de87c30f8461983dc8f0b1e1411c40dd81ba34846498be31aa5270e2d68e64931737dc3588c96907f21cc5a9898b107d11ee387847a93333d2465b49939e9232e239fcf490e7d263e7a38cb883f72e240fd497b97123cca4baca8503f525a65428f3286233a04188493f9d022662173c2e71cad24861738e5880170b9c00540a5814a395a474c0a51cb1195e052800a86130c2432b433986120ce206ec0dd0cad23962238aeb0db5061e697818683430eac0d048c58da62ed2457ce6f179522b67148bca8e931d245fe48a19ce62f2244bc8ad1c3521de04988ae90d31d3c70c48198126349a3e9cb9716c5160652885808f7b110c74943f38d960fca09bc1371cc119ae00f866a8e6b39245e541918e6a2f2a09cc191027111962328bc88f6f02dc6fc4769873e263a3acc76319591b6604a89208527253c3ac40b5816a0a4a35ac08d11d11aa651189c280b7003c02d467d929621a2328c8a70db118f63a588768bcf229451f45d3948a375a2e1c96910b111ee38885c2859f0c2c540415582aa3a2c23d8e59059e34940f3859a8b87398c16745ad81ba0ce22cdce5f0d0e39122b7cb79069915862cc8b77181912763a3808f0da61a0c656449b972e1ffc3a387bd04e22a3c5cb875f16da17640318a4f0d8111ee0058e590e2111de4448e0087df12e410a433b8dae20ac5cc43238c5e1942149c30f0bcd0a265e082930add07564dd8143042506861ce863d082d05be20a83de80c71b340d08bc90b8616fc5b5806308f611dc57486a70511018e03185bf0b860edc0d08769194605bc4a68bc9064622242e38c6b16d6174c6e38ce7145e38041358bab074a126435381d50ed22f243738aeb1536158450841d58d8e06f435a88a112f60752144c769076e19f424d8467142204b42b0841507c20f7450688751d2506f65748b32834316fc2e183b7129a29d411c416f8b8e2f242e9830d06b2285416f83230b9622242df85c3076e31ac5b5875f02de09b40d086a917920edc6688a9a834306f40d0859d089d06f63af83b7174604b4354849d061a2f242d683b1037a2f241d88289127e126c1f78dee837b208c574859b1c4e06f43da8c210676091c0f58e928b5b0edc3548a9a82df137c11c870d0f6e23a41d2816f15d21a742d689250d4623146c8833a8e13004c0d043ef87de0eea0b7c88912ce228c574816f0d3918f60c5832e8b031a9c54d44cf95b62f5a21cc4cf17ae2b7c49241d5911209ac5d581d5123a0dde0868cc4867722241db8a11082a1c22191c6cd0b8e16e45e0838d0b7e170c5b585d3045e16041ad8c0308f6304c18d833b0a820144027832304da08e41db8125142a2f244318d0510460d445698a810b421cb4575845b0d5e225a19dcb6b00c616fc2e1822f179231ac2e385b917820e3419d85d30b020d6c601847b18260c6c1bb80f508720edc44481931b9a08e221ccbc9142a10e436d86e7088e33646cf852510d62bb431e437798060c6c609847b0b7e170c1db8b6b0fa60a445e48a9d089e16441bb8ad28fa7174c2dc8bc1071a03c42ce844e86ef1aac575845b19990cee5e485bf0b860edc6358b6b074a300c23b8c1306360cec3508ab3179e10e456c8de886771f4c56281b306ee08e419d844502560f8219dc8870d423774223833b11722a7a3e9c3a50d420edc5e784390fa61a845e78da48fa714940d44439888a1f4c21c46b39822264a111c8190445018e031819305f5176e51789e9040b0dc41ad416f9552062c171406394a21da41368bc900c62dac2e982050bb61acc4a68e471b5605bc5178a2d0ce60d6c5e08c1318a228541b884c10a5603242c185270a1216744bc821282df2f242ed8a510ed208147238b3f02de25344448e010d6a25d44bc8379074a3794450c46b0d5a043422385088d6b0e945758adf15ca393c3568e830822111c35a46b38bb62f241d28b6b12c2378c2f889f113c605bc6f286b28d3b246c450416f94a21da41d2869d11ca05bc727828905c523965288ca28d670e64356844711ca237c0f48ca88bb72dac5288769040a3a545e48093011e0e942e98c6d15d21f5c69386a7178204b41718a11082a29e40d983dd10ea150c59985db17ba309c2e58de31cf9176e444894d0d8e0de427f89ab145e28ac50d8375004e176c4c94205979229444448b6b0ba62c0c5c68b93172e1fcc3f387d9163a)) (q (ReplayFast.packedGroup 6 0x149a2b3cc99204217bc3b08b2b02ae3fec207900d0acd17465118bc689832ddc26045b38afe16ca12ac0a104a90f4e4af83d28a630e1c5e244e986e20d82260c889143e26ca234c94915d910e633a898e87d719d46c043479b6e0c7a1a1c343068e2f52144c7790659060e7fa84c082cf0a240b38183144e2f2a0c1c16717920a2451183a5114a36ac2988a27126a22242e88be1172a2e3c3ff894912da11a40c1815913a9060e2748b0d0d5a2de437c8431088e26e44da8ae907d610e434481830fca1f1c30b88088a6336ac1d28a230e8e20940b588a518fe27e4444879d1a6e1b4a144c1671292175c2988bc9074a22240b38a1f114a126434e8499074a2e5c14489428d3b2f8403182891851175e5e58b971b450a262748dc306a62ba41444531979214c40ac89d48a632f240b38a1f074a252463f8dab0ffe22245bb89b30bae1d1c2988807104e205c36f874716ee201c40b882712922e3c3f2869d0be11b7e5f083d50fc61a742f84531914a27e44448a1f116e0e6436988db022614c446c86d1180a218c47a46d590ea32f234ec3eb15a21042341cc0b1a220f72337c7611a8a3a8a315c8891341117674a845c89833fec75644bf8eae23240ab84be88bb117418f416782ce1f3c5e443eb96fe1a2c1f58c04830f3fec2078e9f058a19943ba41679a5e059c57f8bc101462f245ee8c7f074a1ab468081870c5628bc5b1835706360c642608a388c57059c57f8c7f1782028c5e48bdd074a1ab468081871112308c3414527a0420c1422ec5ef1b6d061e2238889138a061c5178b6318fa0dd43378a591095061e4448ded16ee2fd43158951141e0d620b3cb770e8e2f240b38889085a2bac22e8187129a2d1c5c98b8d195e1e7c3568de1088a246c0c988790ffe12745bf894d18921b7c10985970e19061e0b3842d1782028c2938a2f030d149e0b38bcb13aa31fc3ed8bc1014610b45758bc908ba0e946f0869d1112308c34144c19782028c2ce85970a4e1c34064826d09811a765bb888912361a745178c7d06ea2964615469d8ffe22245bb869d1d021b5248dc7ff0e8e1a2c40381830fca301236ace5712491b4e61588db1c06246a34ec88916ee1d1c36986d50fca0d2c69b8ded07321a7444e89131c5921e63f9863d0f951b7e1cc8b7f10f2084c28e88c082cf2ddc3a38bc91836059c4ed894d168e32bc3cf8da50af61b7a4edcbc911121b4460d8bcb074a31fc62886db1b4a19cc5178ded1846292c341868b13b53abe382831e9d5b3fd474f82c50bde36dc18f8035806a05b63bb8af10a52401a0b3cbc902ce05b45e080a311253aae7fd8e9e9d533c9433a873a8dbf15f432986830dbe276a753c883134534a67888d289d4b2324751c15716ae1dcc64c866520421dd618f85ef0e090cb67cc832c881f103c3ba4ea1881e404a578caf10ee93a7e57890129d3b3e247cf47679f0e1d9a38acf871f3d195e32b87148e1f1c3c38a47118cae1c42005c00b0e21199682986648e0f414c3834705a0a61c1274ad0550cc93a4e82a87069b6f41543824c6d972e2f2a60ccc190471219605888648153004c0544a4381ba36da36fc7ff0dbd058e0b18bc88dd30e94521409398da2f22047c08f01261ba243dc39d10f521de04888769033023c40c4a4186161e5a1d1ca4117910dbe1b78bc882730e8c09c47b781321eda3acc08f0eb126664cc8e6e9b370e7422e8d9a9d0720942dc86449d031a2c0c18c04997f0a9465f463396ee18ca73ec19b1b7d39de263876098433c446104b63943e2d8a57fcbcb16de2bfa73ac8a5154934a678c8d291edd22de50f88a5116d356e2cb89a68cb7160463d46458a6a192432246599ab6196c32c4a4b888e11145254d9b8886366a6cac443088e25022c6c0b90b1935467888f250cea35424a0c9f91281308678c8d289327263c61089929b2736543318d929cdf3c945bd8e6e95133c6c7968a889ce739dc3df8e7498ab02cc05b8c549cdf19d46a748e39a3639ba08ac11511c518ce69b8633019939be37f82a4897f2d5c82a84be9c3338643564e63941e2a92730c193118210024b1cb770b2e258a4a7c575129e29da36fc097016e1b7a72cc86305f5395e6f683989c930df43b449bd873e26f2714cbcb16d630da341cbc911461c3435687cb0d06111c2228a4a932f2d1c4a689969c27389c1234add93fe2b7215fc2bf1edd0636709818c9a6f2ddc4034183830634da68bc1151a2d386e1d28b5a9c330fc436e4df984920be2161cbcb07620b0a6f7c2a51ee101be319806e937b0c3424b89bc9a97005c6a54de38696218c6314dc7989a264a283c50714bd31c62e38c709b5325346d44c71972e31c20fbc88703ee2eca6e1c59d0df126665bd899898673c646194db78d623472086c113021a1bb26c8cd1d14d530ce4bd8c3293ab2f241d289d48f0f228c3c34c7192c231c2361ca2b0d85330e0558b98966b253459a4a3d861a0da4598446990ba2de4234466185aa23940d446598cb213bc3308cc29333353c51e89989a4f2b843914d2182ca312a688c12d1809336e56b8bb1134a36dc1234a438756290a556c0f5155a011266acc7719e533360318642998b0d547d24cb98b36392c4b249699e3225a2028c54100a1050e30381430f49058e2228163148132de0ae8a40995b1b346884ca98ffe370a652ca2d1345) (ReplayFast.packedGroup 6 0x2fec12343b5876a2d0c4a68bad06f222245b58da7048d0f8605d83e30266017c50683e087c714dc35581bd07b21b446b643e1968624d44a68bad16de2cdc4ac8ccf134a0f84368844307450f86346869f139a0aa4419881d15aa2b3c2088213084e1e3436443d995d21aac26843b595d22914091433382e20ed2181c1730182156209cc1710271017e5e4805e83933e0c74e80350d01061e6c98e42806b2d5c7fa876116560c9401a405f80be2bdc4aa8a1f08c6130445286ab076e1e6c1e2888f047213ac478407f8d3608e202fc05f02c211142d2807f088a05841d1407f80fe2f04269405f80be02ec5e0886c80bf21b45e0805f02663d946b483391c9602943e389651d1634947298e0b1bee0cc43588ae51cde11ec75484c7030e253422186ab16da2ba480390291f4a3fd40c983030da239b47bd8c490d02222420b876709de2e2446483df1d460ac40e44303882e2d6a0c3cbc100be04cc7b28d690672392c05287c712ca3a2c6928e531c1637dc19886b115ca39bc8148fa508f63aa42638c211ede1aac5b68ae9200e3fd47458f7b18921a044a682e30ece23247c1815716ae2cac64c80350eee2c6c19985671cbe2a3423c86d11cd901fe12f816117460a442228ae917b62ffc5b686ab0866074429b84d080bf21b45748d7f17820e740998f651ad20ce472580a50f8e25947458d251ca6382c6fb83310d622b9473790291f4a11ec75484c71e4a017c22183a30db6377c0b981711cda061c7b78a8906461f8c59186911a3602ac6618e5f06060ac40c782851c1a0ff41fc807e80bf0ce472580a50f8e25947458d251ca6382c6fb83310d622b947378fa508f63aa42638c211ede0f845e08fa505220a1402f81930d560f6202fce0b1bee0cc43588e4b17820a1472f8d1b05221f1c7298ae518423dbc6bf8529067202944b28d251cde11ec75484c71cda2c3c23987e31a8a0a945ab877b00bd0f862ac86d11cda0f8472f86811a8a2d5c6bf8bc10a520cc47258d1b0fc60a943bd805e830f14a40c3849903360fe433843e18ab205c40b985291f4a39240c343d987ea223a0e4c88916de12641f0812d024a1d640e4828507b107260cd855904a205cc54081c906fa325a1ecc6ab052237241fa8944853f0de463c413382662f220c3cff51ef61a043ab88c91f06055c5ab8b2b030d0a562e084f884b30a7c04c87e2826b1b2c203413382662f04436413384b2160409981351a9a287c5668e60826b09642c08135143e2b3473041359ef61a047928d690672392c05287c712ca3a2c6928e5302660a343588e0b1bee0cc45728b7b184210e4464825910da35fc49a8ff508f63aa41f5888916d62ba4803894d1f4a02ec14a8b570bda397c2808d1b16362a343f19029197e159a099c25911122dac574894d026a0f6450f85f1159a25f4099846287b302ec16f8cbb06162a043ca8500826b09642c08193026a287c566823908c504d612c8b370952096405d85ed1f4a22245b58ae90d023dec6b4850118921aac1d58b89205224e46fb81350d62397c48d4295817604d2131c313062a2a0212cc259061a02ec02e88891b5e308c14a4259929a02ec12c85cb183e3124131878707b2118c43c43d984b202ec16f8cbb06162a044424263817612a4221839d05760f642f083e315d22d6c09681250da205cc29289a50dde098c3798d97151e20541f489cd14820a4448f825084b309642318a1f01762bdc14acc4916de25340c985ed17560edc44784eb194608e212cc9351f4a02ec3408f7b1ad20964187830b150215641428e5f0d6240a44038df7123509661ce84a91f4a312405d894d128602d40c78285052a33e41288dfd0da22a0412c88b700ba0acc2068c1f134a1a0a4a1c0bb1ef61a046b48e5f20521ac448d88071bed24d64398ad71b3d246e33a83391c9602943e38e8b08f625946928ea91e4a3c4463a8d810eae3fd40ab8e531c160cc45728d1b184210e44648b57006a21b42f68b2b1afe3e0c3f18dee91c70a446fe47e59a9a2f2a19ec58f0c8e0cf221fc52d05b110d621f8459086919167058d691bee0cc43588e4b1a361f9404c829f1afe16ec4188644916f063c67c80b5059e2a92442c443074521e657b8df4858b33441628134904b0e242fa454793ba151a40bc1a1182920263b284eb0f0322141db873d95d21402162c0bb178221b201acff51ff63a8416285ef0e0a00d418f41818e52060439044d38d562ba429f883109a10d966ef8e6c86832dbc57488890d560edc555426384c60d041b28173126615620adc4a9031e2f9c0ad4135831e14942c0886d17820a142ac8dfd02e205cc4368bc1016a0cfc54084d300ba00046d78239080204c409a86088bdb14dc2e5847c8667401c7fa8e4b16563fec162900d0bda1e0480e833309de30243bc873d14ca238a3ffc6ab15d21ffa403c39d13ad1ffe3ae84668f0723ac7018cd880bf3fd47bd87670ef2055c02f8af11ff63a8416285ed203a1e0c19986808fcb1bfc3f1893d1c7235fa3f1ce4b0dfe390c19147db872607ac46c47c7867239923e1caf70e911dd65e58b6f0ee91e765e58b6f186d1dd64a6868e8207040c5e046f9968e1d345b68b348dbf1c1418f46d38b821f0a34ec69f152d1a265b78d5a8baf2524260445d8ec22cac0ab8ffb0eee4034811845c8a4f2bc47fd8e951d42))))) (q (q (q (ReplayFast.packedGroup 6 0x3a8c34088c8810b134c5e4810917960e9402f808508b639f40c3c31b06322b4a042c6b11afe2f045e4810917960e9424c8f651fea017c7258d690f8e394c19c80a512ca1c44705900703363dec241868116ee1d0404282031e221ccc2a98e5f1cd2061c4ba84c708ce3a2c1468df707fa06dc49f8f1b1a8e30cc7b788c91f06358c64c902908ba331418d83191502133422b858308e60b02233c203010a04245e5819b17920e943a0849916ee120c36688030b8e2124233455397820a14101808502122f245e58499074a066c24180f702122f2c0cd8bc9074a1d0424c8b7709061b3440182490b8e2ff4233c9fb1cf6149418d83191502160c0d48cd90af227945d54203979204245e583a50932066c2418b5b02e205cc1be40f786362a12042cbc902122f2c1d2849916ee1a040cd84831ef61ac46bf8bc11eca3fd402f8e4b1ad21f1c7298339014a25943888e0b1f4a17dc05d831b063228545408169099a02141d28b5a810b3c4429285830e66388c2338bcb074a12640cd848306360c64540883b178202ec1c685f70dfa123414286990cda2d3404280f705a2080c02785a11ca1119e72f86ab1cd2061c4ba84c70eae055c26085530d561b3441187b505aa119c39145539d160a346fb83fd036e24fc78d8d4718663dbc4648f8316ae2cac81481828983154c2ae8aa088cf091c5ec87f11c4d0f26023824285e305c40b98e508583149450688a5143e2bdc46f840711e615544d98d9482132f2402f810908b60e744e984670582365c4a68b6f0a4a28346248d9f10d62694376880d1026243c736824703020b7648488f911bd0b0602f83c902130424269410d941a1f142929019203613bc560872d0c9214cc67b8c650c16155c4068839058104265e080bb05ba042458386ab00be36cc5928a4f03362f241d28bc116d6156c1788525129a304c18d8ad315022bac675824b1bc2133414885b107ea134414f888f02190bc64488463019e0eda084c6ab153501f65e0810900f90b7626082dd08c6033c1db42dd8d563d946b483391c9602943e389650e220b7478887330d62382c2608d7f1b6637dc1988e5314d60cf44ba84c720522f045b5894d0d02401c7fa8fa50176156c7458ae51e3230cc17887611f4a2f047fa818f19f23dec36888c91d462a345748e6c85e3397c0db8ced1ede351433780352032406c3bd8ae907c62b0c562893d05e1156e3558a51149e0eac292894d0d9a200c17d882309ae2d843928b010cc20a7a27cc5c1076d13063558a9a83933dbc0e442dd85ba118c26080cf076d13063558a9a8913221c28042dd9792110c02f8bc10bee12241d58bf10db62bac1d586ab16d622245998c4917120b741ef44898d562a6a240c8031a0a396473d41358a4a1b3c09a44738b8230e2233c39d08b6305a21cc1db03c2205471144338ab62f2a114c7630451109e05d8a3c87fb382c1fe43119ad20cc414b8d391bed0a5e6b4829685e3190417842599fea3d944cc8f6f0ece3e0c0ab8e9d16ae060c5958680836f392c6b483311a36096202fc05f17962f240db8b37076224d40cd8dbf06222d6a196cce5048d07be5e581ef19f20c4618d8319150106de6a486811ad20ce472580a50f8e25940db8e8b1a4a3c941888f1118ea11ec75486751b02017c5e584991fea066c7298e0b179240a41d28483051a167c7bd874119de0c6418d8df71eca1d5c54086b10662354467c8ae51192397c61083251ede3e0c6b1818316560cb47d287790c8a0a92188c05f179612640cd8bc9074a120c18c831b15022d6a0dbc1b7126a0c4465681b71bd62cdc02f8bcb17920ec4213837913f6287c4a487b7033622742198246884f0c4402f81b71a9237ac65683790ca61f9421344338902338a213c6cd1006194450686d70d0a1e141a58a6115910c461888bc9036e2cdc02f8bcb084e36fa188c05f03362f2a0c3ce4b1ad21f1c7298e69067202944b28d850622061c3064427889a32da120c95d1c2506de366805f179612645e483a5048228344118653036e109c02f8bcb074a126464584450865109e656842700be066c5e544279aaa1d0467783190636109c401882315021e0a213c379113a084c2c888db0e1a240447f83d6836f283402f8bcb074a126457486ab11121f7c3da8e1d05b206dc213824711b6240460f819b0c6d10ce5e586db085e0f9c0ae8488884f2ddc5e58a59063a18dc614819d1c4d0fae4a583ea8483017c5e4824117960e94373849907f238f2120c05f17962f2441186ab05b22ba470e81b716ee0e940cd8741084d017e02f82410ca62dbc4a68a0d1046064c3eb8c7b0d4a0b64656872d1892227446d88ff1aad0cf66c28adf0621090602f894d16de0cf4120442797920e945748b5b1cda05cc0b88dcb113910367368246867b208c2dc8e830b3228b419e8cad11a909066a4805f0ca602ec65686cd16de25345e4882308862ba42068e6d07460de41208c4910ba084c517859d01e2150414c440d8b021aac6ae808d08cd0ff66fb86b115390fae441887687c31da45e4844502ba0e8a099ca891edd017e5e4805f026635245ff828d129a254a1dacae907ae3a32099c3e1178214fc09986490e5a147c4978556826704cc02f893507c22f041da83eb0da2110c1d143eb8266017c1f08bc1168625345d6894d0a7e2ba44448b6b0b4e) (q (ReplayFast.packedGroup 6 0x1bb2084c9f30b8a0a52060c52513fe1bb414e8e7b134902f65e083df0db6108c20e846105da2f541688055021502d640e8833033606744a48b6d0a022a8c51b83c315c223945c589e713de081c70089e303fa2f5a03cc717102a00944d287230d9e223c1db848880a7017c042804709a62f02027cbc1106215ac5b681f1145e13c411485990a722ecc11c404781760e340f8400980be2f2404284a9031e014c1d583a70752310c5a08079017a27fc29280470b9e16ec060846716d625845118c8900122dac0c786d115020994035863b0b3a153c5d985f90472151440a89af1bf900260b485af176a1b740048af30aca151c326864b0d42168c5e7813d0412142c55c84ce808f27fc1d383a91682063c02f84a917820e3405a828508ce11445408e051bfa18b43668dd1008e013c0b48af31cf6085c55686630dd2090c3f080051d3103064b082e8817b063c095825f02b6374461240799792014c1d383a91682310c02f808503e201e41878a8105e61b7203cc1651ad20ce472580a50f8e25947058085031e017c5e48053074e0ea45a08bbb052e394c0f8838707161ac45358d850e220cac5e08a551afa03046fb80bd03f618bc7bd8fa5074a401c7fa82df15ba0d64788836b1e3225ec635807902ca351c37f8e8b0d9a06da03cc0791bfa09dc81485df021101e62928f7b17920e94803808509523fd4262857f2052042480c85df078201e2060c3a707522d040c784a917ce058412f812702b611440b48bb50cd608bc3668047048636ec3094053831e017c5e4808509522124292810d13fe043c02985bd0176030405f8355114a2f042b18961039e2d047068c8f15020494119844704a6237440a86091311043602f8bc9010a35a419c8e4b014a1f1c4b2871102ca382c4248df70662394c3588a6b1b0a0cac0c790070952076c7458ae503f6080c5e08d7d14aa0c8c78d897b18d60b3c06080bf08ba351c11a8195102a078c042818f00be2f240ed8e4b1ad21f1c72988490d62382c6fb83311d162b941018bc114aa35f41918f1b02ca0ce4052896514d636144bd8711065607ec6359007059e030405f845d1a8e08d40ca881505ee16f48148fa505660eec08686990086077c13b823f117616920efc2530da2017c5e0881505d6063c0218bc900be1a6404284a905ee14941af8a5306d6077c02f82ef1b2d077e0c781df0db60f6c22a812d17aa085414341e395020fbc11b41cf93fe149402f800105660b2c5b58a230d52021c135888f076e08e40e786191b9a2694579860f1b2e1bbc40a857f1c61014e0c784a900be078c0c7805f09520004159830b05560b2c5b58949043220542d78dfd17e6014c368828500062f042e78a230d52021c13583b70472073c5518dcd048e365c6ee421992922dac4ff8525031e017c14e8af30c1215fc10b8219071a0a141938a230c36269a10ccbc10b9e288c35483b70c31078e0f188150b5e37f42668a8083c7043c2338bc10b76173c4ff8525031e12a46c184c515e615fc327821708da0c3c61d83531502152c6f084571076156403b84610872110410c821505fe078c1cd8cfb06860f2419f446d8afe063c2548949144611b45b586d11502099431d859d176615242a2823888db152c6f084571076118421c844108da0852266c06b135e18ea236c38706c60d82233c18f016a2a0467c432780fa3504121429d96d614942e285c113d2223c1db8239134e380455185451b9a11b46cb8cd8821f27fc292818f095208bc12486cd100637445798e7b042e25241938b6b04920004159830b05560b2c0878b970b9e231414e410f97820e34142810e864f0ba45e0838d016a0a14540810f1bc200140d48cd9048d0ba65cb85cf144627d46b08326853b1aa411c410f80fa090c025810f1559077e21d88bb03be0854096828783c20aa42bf8731053a183a086cf7b1782401c7fa8109021908d602f8bc9010a21246fb86b11c16076c1018bc114aa3a2c7258d691afa0c8c3e38e5306622b9478d900702ca0ce4052896514d636144bd8711065607ec63582cf018202fc22e8d4720523e947fa896b061a0cfc7bd826d16d6042480c901b158a16520cac0bf018216f40c784a905ee119c17b85bd2052080c5e08fa5109214940c7900709523fd41dd8f7b09ae2dac323864909de042434c8043046a11541748b7106be06541b586d1050e094a0cacb1505ee14940c784a906be294c1b586090afe0654394874119e508d636d8d97085a110421d8e23046a077a233ca81046e323c2a5883b024a110423082151b3911762218e0d0db60c2c1dd83fd85d22e9a167d0291f4a063c7fa81f1070e0e2c7bd82cf1a8e0ff42d78dfd02e205cc13b833f06b20dac2ef810900860a1c45d84550db50ff61678d471ef607c41c3902904062f047d28ff508ba07c41c583870a4a063c254830b07762b741ac82e9098a0dac36d8d970afe0ff222ec45d061a0c3c0848a812032406c31284570ab2108c220828688bb07c41c583870a4a063c2548add06b213141b5857f05e61b6c6cb83fd8876085421c42cf96b60b7c65d82ce87df049470841e5831e12a40f242c18b1e153a101c0bb177507962d78dfd150201ac31d81e50871076e04282490d9a07c40dbc05f071a2f045d24109932604220cac1950de61bb40968d9703b611541f741098ece) (ReplayFast.packedGroup 6 0x2d1c3a98837199908660ed80790432076c03c8bc9074a211c0ae8c03106d08666cc8c6917820e3441b85bd100228342be8db50fea1fa45e48e25074a167c1788c7d17a637846548a49198e38ac240824680f3076c10c8c69178220dc4078a0d0afa33ac1198b4717920bc466089f100f2391c49b8754846731840ed8c691782086467586d1106e15f44078a0d17920e94178859f01ee049c4a48473198227a46b28c0f1a5a0b4c5f6886311ea0ffa10cc1db043208cc28d874d168e25343298a948467076c10c8837075e0eac0888232826b149420381351be104460ed8c69178220dc2de880f0afa36d44a68a0d071a2f2471281f111220bc4524818704962bac14886ab02222eda119c0790df108be43589968433076c2be822f080a076c41b81db043208bc5e4823516ee401c72f8d6906721a1c32b8f111d1614142de85bb178222f43e388e9197234944ba8e0b18c237dc19886b11a3a2adc78c897b18d617142e09029101e15f46da83d50a4a25243408d7f074a3fd450689e90b3e3a5c1198f6514923dec5758c330eae28844648659064a1dcc74a831f1b6e17bc8108c991ac63e0c7b78ced0cf2364c32084af05a61b442c1423583b62f241178c610b8a17041d2845b046714944e98d971be2101a117c219141a076c2be8bc90b3e087440086cd0ff630bc6018bc1063a0bc45248c610a4a160c3768e2b0902269210ece5f1ad20ce40ed86870cae3c4474585050b3e3d947d28ff5141a15f47bd868118c237dc407852518d20c245e08d7f11d232e4678889105e23494705831d0b0625d43588331149212ac2638a430d161d5c55b864102ae3c6461986791192351c5ab8f6f1f062cac814818284073e941cf8529193e3dec7b288c91ede2d5c10142198432076c41b8873141a27c441e421983b620dc2de883f03e20e346348bc0842f1aac418858c842b115421d86da841316f42dc8282828715dc3d98142840f15c427242039f061d8459581570a4d08063df897083fb2e4c51841e5929a01220f1cbc1144621120efcaeb0245076e0048934839f2de472a41c79ad20c441908b9f1c1505964478c0701690026004810b02ca31fc5e541c18bf22afc50c85f8836f0cfc1b48360832b04940cb811a82ef28b44b38ea682cb059408580090f3e2f245b58889145a110c7128cb515d60fc40d0846b0a6a13fc4a64165979200240858165073a110c356416582ca200c2928c310326196a0b2c00917822e7c5e4410b801221bc085415b91ee237a09cc6490271042e08580091c4a21b209cc5351bf5049e1d28c2881e3222424c8bc9074a2ddc6148c5113aa03c2087cc2104b1042e5e480090216043c5e5815913a9043e0048bc10216043c5e583a51112049c6288b7701e1049e0858bcb074a12640cd848281e3200c5068525043a1ab45748de108121f2c07881c705f605dc54f410f973e2f22085cbc9178200245cf81930a4a200c618865a821313ec6d040f1941a111c3de81a90dda21ac5ec40eb9cfa2f2a074c44319850396232816b179103065cb838d03e10216324872d1ccd01ae3af88231ae9013e575869480130024042804f1796066c420404f80be2f24042800901ca011c22d839d1b2e0e8429284a906661b6c0608b41088210ec0cc830f00d607c417b84390716085402740e580122f2402f808501ca14944ff80eb01d204e42dd839d08b60dbc42483a11682274c6cb80c103ca18ec6c184c50352373c2ce867b094611ba075cbcb1cfa0c541898a810aa103a602f8bc9010a002407285cf13fe14941ce845b06de0e8471d8d97150209944b08b6f045203ac11c88dd03823a12072c05f010a2f04023805f1792021400480e9178202145e48009073a017c22d852501ca05c40b9896116de0e8405d833f1b2e2a04598863b06d216744528a1f1d1e23cc4d340e9979639f418a831315021542072cbc90012017c1ce8e3a81832a04216402591ca393c376810b004a269205ec489047102d636686d10ab101e62e284f880a73a1c6024009810a2f2402980090d560eac54d40539796066c2cf400980121aac5b6805300f215ac41883d3129208a471c89ad0472051c2b189a501d101e602980090d562db402f8bc9010a2f0405d87d313fe14944a4807900a625245e4808516da049c042805f17922f0405d817102e60cfc598836306d60da43688053129200244ff86ab16da000415983bb0596043c02f8085179205c40b9833f05660b2c1dd8bc101762cc41b486d10012014c292838d0d562db40ce823b01ca2ba45e4805f00a62f0405d808502e205cc19f8b3106d20acc16580b514a220744198949033a066c084823b077600041b1836b0da2212429289ff071a1aac5b68aa1017a111c2608ddd0182204c07884fd0d12269412389e51a2e1c82078c23901d6145c4f182470402141a072c3f509ee389c2ce80f10a820bb41a8875b1b2e269407284e6821f043c4248525178202ec1488dfd02162524424852513fe2f041c680bb154202f422384c10181043e0868ae9021d049e540863b0b3a1ce203ccb5b02d237842ac84c105220fd403c86ab07ea2db400082b306160b2c447810d021d01e603c86ab07ea2db40ce891f1c4e096c4d283b70e461404443888e821f1aac3da8b0f154213fc1238b8913ca284c1ef410d828e297a085c8e50e06))) (q (q (ReplayFast.packedGroup 6 0x1b440b8817306fa03dc4de886d11122f0455180bb0bda017427f410f99d62f0443640f78a4a203c1b982330af615f45068db50242197c1bb8cd90e8629dc106825880a731a441b8bc113e62242027cbc9074a0584423403380b201e458f81db00661ec4407868b05c900ce5e4805900f22c4458d8b1f163a076c6a48033114e228c67881e90e92165c02786d102e205cc1be805d0d120fec47d840c809f00cc0ed805917920e944eb80791622228c58d88a70e92165c58f87a50a4a203c6f0877d095500ce01981db01ee35245e4805900f22c4458d8b1f03d2013c0b8817306fa0572027c1e9141a0e6450080bb0a4a0e9446f8e031232227c48585370e7a013c119403383b603dc4078bc9074a016403c8b1116362c7c58e811113fe057c08786d10d2607a41f980330e5a214c1ff8053088e04b424b83db10ea04543ad87ae8067057c58d8032821f01e402c811117222e2c0ed89ff0a4a203c5e483a5163e115c2238a1313c60b340878e050522295a019c9ff0a4a00cc3e1410f8292043a088cbc9074a01e408840538a4a203c1d2876d0932014a087c811048d03de6a4828d1791030e2be8379045d01e603c81db17920e946348bc101ee054a03cc07903b601644f9883680f32f247458f111ad20ce40878df7061223a4388850503b6166c6928975126a31a4061821d178222f470586b10662347455b859f1eca30847b78d511fea131c7d286810ec235140ab8b5700f1043e5e4828d03b62f0463440798b3e20fc3408f7b1f062cac814818280b3043c0ed805900c620da03bc7870ca211c426f8cb318f5016603c81db00b201dc407886d178233ac36882d300f201dc0ed8059179221b45e08ceb0da2043c162880f15d215f4506894d168e36d453b8345131a05443a1824711121b620aec05d078901de03c80591a6a21b45e04059821e076c3a6807713920a4402c88550496094436881ee80ef043c03b8bc903ca216c2c0815d047e229c73085cb04d108fe0ed81e500f2043c5e480770e9a2db40f4839902ba2ba43558e1d1112216c44f86d904d2091c18687da82bb2ba435582e307560584222842e828714944078b6d0e9a283438e814307c6091a03bc10f03b61d340c980770f622dbc42d8b170f4a0a4442a859704a2223c0f740779792076c0f2810f0e9a2dbc42d823f04d207a403b88a70b9609c4730407783b6043c03c8bc902ba08fc42d81e504d20c34292880f1a920e6402786d100ee0e4c1e241ef902a0b4a0f4c5910f661e9203bc49716de0ec446c84f311be21d42238adb188e014c20a872b134a21f40f4850f1456286c32e404f87320c3428684b703de14941d88077050e27fc1c9835d113e22ec027428791b2237c43a8447188e0f9c34a42698a4a076c4078079021e08cc2be8a0d129a2d1c1ea8db5012a24bc29b8a77131a197c12c87430da2092c14883d884b313cc48c8aef082108fe1d88161088a10ba119ca0d1b5105761d8874d14020574574816110aa0c3428681ef16f212dc42d8d4910c22a3c03b824d06ba09a421a41ef891e12c424541e5979233c46a441398a4204e20aec57d03c9043e0ed810f17920e940f78ca913aa05740a941ef83b6043c5e4859f0a3608cc4518751141a15f4400823f15d207bc11a85210a6e045c3038c3105f6047c69f423f874a04d44118653012a026429b870d13ae38ac35288e50e4d08d61d2823f0166094a0f7c8a3074a20043568259088e07ba0b1ca0d0afa0e9440084bb0706121c69688b511660bec1368e2b02c60b0a119c10f1792167c0ed883f046622245748235050632a211ac07911122ba436c810f1792167c0ed851b141a0e9409a8235047e02cc129428396ee3564645425982b22752129cb770d56208c71b423f86f228342be884b048e0c746b28ca6846b1d3c6f187508467043c0ed823308663402119c10f03b62f242cf851b074a01e410c8135125e14dc57489188433167c50681db0afa0e9425d8383069a29245ef892f0a6e2ba448c413586f204d41a5863710d2080e2568ca683df1ef471582fb116504d62be8a0d14923404434865318c6218c63d410f80f23c9433a8e8b1e2235a419c82191bee0c2447487110a0a1cec0ed880f1792167c7b2883f0afa31a41ea8db50186131c5e08d7f117a382c35883311a3a19dc6928d5103de401c09a88a520523e947bd82030466043a09acbc90432076c2cf80c318d22f0445e807903de2ba444490071eca3a2c6b483391bee0c244748e0b06621ac468e86771a4a354479286751e221c44282873b098e203c2be8db507aa20dc506883f074a1b6481482031f4a287c3698cc113da143c09a88c3088e318c6ef82d28467364c19442038d023fd47bd8889097e13bc26d8a2b1bd907be5e4859f1eca01e47458d69067208646fb830911d2076c0618c69178222f470583310d62347433b8d251aa220fc7fa8f250cea3c4438885050e76131c34081ef156e308411988a52052080a119cbc90432076c2cf80c318d22f0445e8079107e1a0479286751d163c446b483391bee0c2447487110a0a1cec7b284c71c160cc43588d1d0cee34946a881ef156e30845748b7711123fd4506857d101e40a41018a1f0da63304234850f026a0b4c5f588c30d962a4460c42199792076c1468c691781043e792810e80f3076c03c8219129a) (ReplayFast.packedGroup 6 0xa064fd857d12ae26441a2880f0afa1d2c140868b0f621e22140c9fb0b8212d44d441339e4a04ca134c9fb141e17da12cc529200e25da129c5a718b20b52125c29114cd08fe4078cf6846b26947048246817302e4123869f0f5908765ab83370ee6080c10e831e841b081c1068346846736dc4bb8218845f3dec0f2422d9b220cf210ecc99040e36da027c095009d024604680910f0102a600680a8831b270c2d6818c8433408c6c54217a0421c1a106d0211d25081e8108d8a840740a474a41efa05219920f2c73f0ecd077e263876683b736043ab41d58e7e1d820e4cd1d0ced071e6268f7083830eac21741bb8e8e094a084c1091795014e5bb8052822304445e44127824e2f2a0dcc45b03bd06ce1998bc8805317445e04019803a006401441a18022352a0c1c32b1d5105f64a48c7c82c7200c2d58de9199d057648a871a82a30ec45194149936a286c50386228233046467e4143950221ea09ac0bf197504564078b47129a2834169884d022a3362090cbcb168e1d343ba411f9cda2fac12340bd855e02f208bc96b12c20b7a08ac02511a20dca061c519106901de395872f0d2d00ce40581a1085d0096012818f006500d636c88da804b00940cd8032804b00d40618033033a2f2c08b8bc91796030c01286510ffe00d403b839d16de00cc0ce8ae90d561d741db81211422111420a8475025a206446b84df0229045e41f8a0d0afa1e7428d8653168e2f2411683ab150605f40ba8a4b037606e41ed41159c5e1f0460540c38066066c061410b834e2ddc0ce80cd0b2e064c1a083b7047206cc15c40c38066063c5e58035006606745b78bc903d2042c41b85bd101e1aac0c98d49141a28240b283e305a6030a085cbc917962db401a8b47006606744eb894d195d035e5b7888915d2291435585ed1c7d0096012819b00650096019818f006a2f2c08f8c6917822f240128d99071a0452012c035023e2f2c019819d0f3a0eac4148b6f03d22d1c3ba894d101e20dc292857d141a27cc0858345131a269443181170d5609c401281350b2e223c03e80d70e4104d65e58033033a00d43ce83ab1052047c5b7857d129a2d1c5068a010eea20dc4f9810b068a35a46fb8309067223a465c8e8b1a4a3c446348d7f1c160cc45218ab71eca30cc7d28f1912f61c44399897518d61ac48148e5f019a190433c8d471ef6072208fc035006606746308db30f39042e0238bc1006a34ba078cbcb01e21b0201ac033033600240ce8b5e806700d449a810b100200cc5e5852504e2047a090c65104e2137c6548753049217b412981350b860edc0908c7a826b16fc17d83b702431c3442f411f832630c463d41159046200465485250d9a09240f88357097a25ac5a3857d0a3636ac6188a77068a36d425981510d4a334a088c45b073a305a087c0bb03e103de5e58b6b148a2d0c4a684c281e3328434740bd86162d6201ac035001224d201ac035106d01664ff880f0a4a081c14085cf076e2dac57c80590a06221c0e08aa2806b00d44f98033006a17142e08bcb12c222b203ec3b7017901664ff880f0a4a081c6ed4035822a203c5e4811f00663a2c7d290291bee35a44c58a010d62043c692805900fa33e436882d3017633c470586751e220ce447487110a0a25d47928c751b022f2c3408f7b01e23c646108993119200d47c18b6b1ede04442f68f6481e331a46bf8d6906522dbc6c9811080fb2f0443640599d163c446b48339022a262c47487110a0a2f243588df7023e043c692897514023fd4292880f205203c41d58fa500662f2c7128e0b01ee02ec1c68cf9008e393414286d11ef63d941b982d30afa1a045a38c691b6a131c43587570af635fc03e89a50c820ca4557811700b103de08a880f01e200cc5e58bc10a2a0edc52886cf05a603da08fc11500662f2c5b7874d101e03c4527811f019a0b4c2cb888e823f00cc0788bc910b6352467886ab17962944506874d16de07a40a1870d0b2e2e1412586d1037a030e0618246822f2f2471d845b0da2362208ac0f10756275a088c80f0afa28344a68db501860754123410f9ad20ce44748677038e347207bcbcb16d61c342ca856309bd03c60198bcb0e9a1e7203ccbcb168a174a02ccc33200e3a92027c0b30e9a085a019c04f03b600cc02c8ca91a0201e458d83e10d422a6a03cc1db0066013c03c8bc91a0232a464f883f09ea2ba4444828280f30e945e440538e8e1ec43518306809f076c02c803300a6013c2e18193163619443a44053809e00cc031404f83b600cc5e483a51002167c2be8a0d009e01640298bc90b3e28340ed857d006620043f787e70fe601e401980f701e2014a03cc0790469013e08b8611009e054c18e884d0ade075207bc0f700a6076c0198bc90432228c0b140f783b620dc02c803317920e942cf8dab03b6014c366851b141a15f440087e70b7e300c18e807906f22134631834d10c62ba42188239122e0f5a03cc52106ee181c08f835080a7076c02c80331792167c28d8a0d0afa0e9440081350ff2045a027c379141a15f44258247040618da019c1db0066013c5e48053192231a45e04053901e149434583a505a612ac2238dde809f013c0ed8bc90066016403c8b1116362c7458180f703b601645e4810f02e205cc1be8052821f00cc0ed805900f22c745888ceb178209c42ca40f7821e)) (q (ReplayFast.packedGroup 6 0x35fc5e082c31c1637dc15a86b11cb624846a981c91d1634947b28e6f1ef61a04464815503f6077c0de80a91e4a1b440b9817102060df4788899d1a323e0c6b1833701d622245bb8ae9143e22943db85d708d2249474d811f15722afc19e40eb9f4a2cac0d180eb200d040e08a8bc9015e1b440b9817102060dfa106c1bd01522f240cd859e837b2f2408a80a9015e0b4c1758a05021731244a68b7715d21aac368817302e206f41be82f30b4e083429e810a85e736a41c98baa85d702a4057830d11350b4e4b18372857b273c29641a39a56068a140c37b0db5085e441888e841b0b4c1a389cc83cb23ec73640a9822a02a436688230d560b6439783d90a7a2ba42a187b517962db424e8cad0376137c0f28bcb093a137c411874d041a085c5c98614842f22b42df87ec841b2f2c3a686431ad61fe442c83b683cb286c4df40d79cba0a02054c1151c1637dc15a86b11cb60b043438e8b041a34941958ea909a62f046bf82c3060e02a41838fa51e4a3a2c08a8e0b1bee1ac41068d250d0e134c5e08d7f05862dec15a8e5b05820cac7548f7b01ae222408a86ab0da206f45748bcb16da1d340578c45040a25ac517889d0d121e746b385a681af3c4433a899d1b8e07941c182f281533e947928b7b1ef60e6c7888675133a371c0f282f31e4a0e6c33a8f1111123e943558bcb16da1d345e480af0bda02a415e80d709de3fd410b90070f3a0bac5488399048e0de4689439b8d562f2c5e487951536110c1d142f39eca1c043408d191fea0bca1c1c39b17910cf6169892b10660f1a183cbcb16da1d345a3816707850b0e7458c4b07060a0210ac9f9114a2aa2106c2b51cb60cf2101c6cd10563352021cbcb17921a640d380af024e0e940218493036214c45ea41b1842a2f220d1c20d0eee0b0c10140c7860e2f22054c0af0b52226c5e880a912d60c2c517847d036221b42a0859d178216140d180c6873705c40b980af11250e2e19f8dc0870f0e746ef422f979210f422986da842f31d44ce8f7b1b8e0ae411782168707079c72f41cd90fa07321bdcaeb1cd90dde2cc8b6f11a90dce1388193019e08e21b5c88f06650d8e6fb8c3e86bb287c67043558e5a2f921a6c5910f450d1e1488e6a868739b45fa433d9242166c0e481e717ed040e3db85d71d360a441f240f38a8214fc08180f2843b401c59b8ff504390ce629188e682bb245c0ae43338a461cb444c83228663354c15f432990a209846084225978208941148a28864f1cb470f852f19fd02e605b80b1012e20c405c4285987a0a12191c5231b5900a64188028864320c44e642859952028414281a708f239ac36882d2862b287c45289f90bae2224574892711b50b1e2c98831144625245bb899b07a6223c63b40318d3e1ca44e6803105220b1a180c81d09b90bee0cd824c859b25d416642eb8f62098454b42e99c7206ea155c6ab16de287c0678ae91112258c0de83b705550af66978bc10f6616440f482bd1b790b1e6bb8bc0823b1aac4b1811d15350a064e18e0b1bee1ac46a98946842f2d5c0ab821682873e0c38a814282cf258c08ec0cf076d045608a87cf1791045608a8d2f178104661748eab200e14a417541159792059c0b58a02818f031c05340c3822a0464061828082332f2408a8119004a0e942218ddf023a2ddc40782d312920de42f84119822a00945e4880f13f615f422186ab074a317c6ef8118823b2f240b089d4822b03e45e58b47023a0bb418486d1022904766348bc081f32f24012857d033603e405d849908860e945bb86e70e82317c217817302e20bc4407837d0ce2120c673805d07f222243b68c41023a30540e54233929a380207ccbc11a5e066c5e480250afa126422183a516b61d0462f8ddf02e605c4129837d101e120c6b2827101f208cc2de8ce683e3097c0b08301058d062e1f9807c8287358c17d408584e202140b981711502114419f8a4107fa1b6a042c0251792110c2928143008e2f0409a8b6b16b607041778169075211445a0825b03e2045c11c8a2f110e2a8c54f818b09fe021445888c70d69050e0128bc9026a02f40a142cd948e30cc16643139792386c012431183422a04184cbcb179200943ca874d1c510bb65e58b6b17922ffc1764307874a2d6a182cbcb16d62f240b580250f2a2a9a119cbe306f50836207820c8407080c119831e85ff29e453786ee85f70c9410bcc9915e2085a11fcf2516f608fa140cbcb168e375c14083b685ef077c179cf831192055c5958d6305c73aac17140c393f6030a175c40f042f081c10b86de85c70bac1718529200d0ba6695877703de0ba418242ef979237fc01242e3881e0b8a176c025179211345e58161129a070436242eb9a561ddc0f7831f05d31c141038219058625da172c6ff05050b8e0f782071d5d0b464fd8af70f7215cc1a2898d14ba08d2167c3ab148a210a166c8c904390b1657b81931bb10b0e24f8ff480170b9c00542c19242002a0c6c18d12410afe6c88d2114ea24fa15cc8c90d010ace28f8084855f25345a18c011a610aae27f8aaa82330ddc08c8720823b0ddc08e429d8cfa08e20e5c26b03950a5650f8acc81871714061423f8cea076a07ccb6b047e33cc323857d047e0de407c8294852f2dac4a6823f13350a5640785150b6a2e7411c42879782191c16042838cd20afa0eac68103a9) (ReplayFast.packedGroup 6 0x13b46418235111e1c4c18b413596b60092025c34f00962ab2090cbcb12de1dac360411f82e2065c5d480f6822f2f2c5a1895b16c904560b8800f0026363a088c91f156a08da06ec0dd1c161ac419840d981420362085cb971cfd040e56b892f067103e666b88d881eb1b1c366843e814b392c2d680a5138625947058df70d62354c11640c38cae1c443438e4b014902b66a981391afd01d6148882304a101a603480748013011c0044085929227ec023800900fb02c4059832c80f3011c0048ae902460de444489fb15ee0cb42a68ab114fe21c437b85730d4e23b45824047808e2f2403c804701862f241d2879f004901e6184816b018501661db84c2808f01e402385bd1792009402c813505be0c2c5408443074501e603c8bcb1792009402c888900fa110c09a81a115021e54405850080fb01e45e580470b7a00944448bc1145a045c4d14079808e16f402c82f90049011e5e4802500f2021402c8bc9004a04d403e831100f22f240128bc108860e746cd8ae9008e377c12940859b36030a03ec059004a22246a6830d1782017445f40799792009404280591792009409a8079062201e45e584a9004a0aec5bb807d008d0216061816b018e0c1203cc4a9004a0aec02c8bc916ee110c444819b1a9a0c341d2859f1782017414b8ae91829011e0238ae911122f04516853f050e01e203ec0251792110c5748889102d01e61cc891c80b3016403c8059004a37940614079860a030a02cc0471792009414a8ae900b22f2c138844305761aac03c815f0682105c0b7807c80b3057c1628084808f016407a819b1792009441b85bd008e20dc2de8bc901ea16ec5e08a09015a030a023c04705f22f0407c82091a5d03d65e480f51b56030a07ac05901ea37e401240f5979203d46d580c281eb016407a8427004903d65e08059061a03d402c83a5179103d64fe884281cb06e470740ad80b2109c0124085979200941d280c704c602b2023cbc9008e2e7c0614059979602144b080e51782145451180f5179602145c880e5178216ec012836f00b103d65c18a511b6103965e5808501ca030c012836f1792110c1b480bb16620c2c1878c8f1502096c0e0816902be062a042c0251792110c5e58e250186011c09a8bc10a2a0212075c20704b20862066c9990efe353a05cce0b06c501ce14182fd1a31015e1bc860314ed014e4fc89610bb2179a013cd15048e236c5058026809f1edc0578371188a0d6c18e8a2f183d010e5178a1f040900be3558bc9005e02bc5bb804f0f62010c133816105461d1c32a8053178228d435d81a51141010e02780431796015c5e4804317960e940b9817106fa02b202bcca91409010e0218bc1009e09d45bb8bc9005e02bc3a6807302e605c405c837d1ca20e9424d8285065203340d7823b0b3a0ab402b40b98e9a00bc0218bc1071a013c08a8beb015e1b44714826115162c3c2d382911046150412881f30c6501ce08a82710e9a00bc0218bc1071a013c3948b770d5602bc0b4855100e6010c35e8bc080e7033431985970a8201f436787208087013c39487b1179200bc05788311a5e014c05c85611796066c3a583a50d3220840d8848d00860c6c18c818715020b5c17d888f04ba0f4c627404f805e01cc1c6804f179602bc613817d16ee0454075816906ea03d4081874710461b340f487b50de9040e0278bcb01d6281207ac04f179601cc5e4802f074a03ac22b8441085a118408a816903620e34057817d16ee1aac0d3866d19d6123441186cd020209743da8051189e0ba407a40eb805e013c5e5807317920bc40b9817110ce0c52056cd6f179501ce0278bcb005e2f2408a8bc11a5e1a6403980af074a06c424682c7189e0974056845704ae09dc45d40ad822a34bc5e4804f17960b1c0398831005e02bc368817302e231dc1be804306ae208451781bb110222fa027c74d009e36cc630879c809f00bc027838d179202bc4a686ab04e203ac085816902220e946138b4706ea040c36686cf08f201f42b583f504ca165c31e85750522093c4c6839715f602b443a837d035a0a845b489e90d7104465e4802f009e042c075838d015e25343a68b770d562d1c7148121195e293c6f0811116ee279c4f98bf50c7a0daa088c04702061b344478597170a1562085c04f01d600bc1c68bc9129a1d345bb86d102e605c41c58b47195e040e5a3811504e21aac05783751b520ccc56d8ad111ca0c0419387b500fa20cc208894e809f04545e0804f106225345bb86ab020604540278831129a2ddc3688c7719e5040e0b484d10a6633ca05ccb6f0e9a166405c40eb805e0e345e4845b036602bc088842d073a1b440b98d9706660e2c6d48374815328bc637402f979200bc57486ab082e275a017c1151c1637dc15a86b11cb624842698d7f1aa607245e08ae90d5602a41608f250d0e2f247bd8b77111203ac3a388230d9a32b42a183d90e461ed471b802f0a7a1cbc0598c55074a13bc081811501d62ba436688230f6a32b45bb87470d5638dc0598bc901520e94057817302e209141be8a8f0706042c0a9410381ae2d6c6c28f1106563aa463a8929151e076c7d281031eca0de44358d510dee232455e811f0326018c138863d1ab9047e10e8a91170e0d2c0e18c631456189a081c36d061a39d45c0892481d702a4502820d0cea04545e4868709a6)))) (q (q (ReplayFast.packedGroup 6 0x2fe09380231292046c04280bb19ce002409b80bf1bd61b343cc8139159e2b5409e8a5d0756296c33388e5199e20b416a413d824e04dc05f80230012252408d80851bd61e6409c8447117201e209cc6cd004600246f5811b179202ec673819b02c638545a18134817f008c05f41379b562f22093c023008e017c63f80248237008c5e48025008e109c02f816b0625045614887eb07c9044673a8a0f0a11035e624899e80d7377c140405791b602646158247088e23941b24053939a312410a40239792014c011819b074a054c02b8ae880c71aac71340578e8a281436880bb17d227340118e6d16de253402e889c80a72f24011819b074a054c02b806316de1d143af80530f4e2c1c5818b09093202ec0c98cad00d62f243a2853701762fa41ec406b848e01ac096808f020d01ae366802f033609845d781d90afe013c1c98a4880a7008c017819b17920e940a98057160e2c0c58480630ebe02ec3a28be9093209846848c1d03c2036c04786cd00a61b342bf8b6f112a0e3463380c501ae0444191844711ca22e4035411193f229243af82470b221062029c19300ba04440298d73154a013c0e18a0f03ca18a206bc6cd0ebe045202bc023005e066c5e483a502a602ec3a28be904c2046c011819b17920e940a980630ebe2dbc3a287a700ae0db46138cad0f7639d41e2405780c6008c0cd8bc90e8a02ec1d28153129a2dbc3af87a70d9a2fa4656805716de1d7c3d386cd136e3a6a02bc0d700ae102a08dcd0903c215fc4a6811114ed045647781850b122742088c9bb136e26943668cad06f214dc1a840d781323a6a04ec9b70402357c1bc40639792008c3b4809d0d7a12640cd8161024e36e43a2817304e61b4400083ad005e079c36384b900c6008c0cd80bb0a2601742c084010472137c2c58431136e269474d87eb0faa20b45f08c0504fa35c45fc402386320c6c0118a811791009e587837911121aac52c81c30602057450d8a2b004d034e3fc851280b716742c8841b14e5013e41189cd16de2272020c003139a3902011c0230636003c09c83b90336013c08d812d04c202ec3b8828f00b637841458a050d9a0dc4148831d036608bc57589cd1cda010c44e8cef03a6124440180411675013e05d87710516281402d86cd05221abc16c80430636008c0078139077202ec3b88a0500b61b341b8826d051e09ec18e819b0e5a1ca41bc81c302be013c44e8883026e26945b78cef0a7a30d424a8239164e15a45e485d9104a11642f9811480b70c6c011800f02720ee46f0802f04c2008c09c831b001e0ee4088805b141a034a02dc87510e6126402d81250bb9034e05d877105160c6c011800f02720ee40af815505222814186831d0336142406b819b04da1dc414586bd0522228c0698bc90a221b3409e85371991035e366884f0636003c1dc830d063a273406b8d8703d9057e575854a82ab157c09c41118636008c00781390772066c0888cfb03220fdc2a54111800628145b7875f0636008c0078139077200bc35e80bb0ee20a44186831d0632066c0928cfb14761abc3d587bf04020d74088887d0692283c1ad415196ea1b0a09ec239164e165c0da83790b2e084c67784ad00ae265209cc6bd16ee02ec3b8828b140a1d74355802304da2ba409c85ff1ab90446007802f0336098424c81250222117c2bf8a49109608041a6402381761dc4145802302732ddc3b88291140a0c7457480c70d9a39b44e683d901ae245c5fa40d786f222741098a2f191a16441ba803480470df412d802f1c9602ec3b8828b1c16002c17386bd1cbe0a3c13d8291140a0c347b2831d0336008c5e4849913aa031c21683a519de37dc7888aeb0d9a10bc06b831b063a0c640578bc915a61d145408aeb140a2f343668355161e260206bc2b5161e35fc73280a50172035c4b2832b027a04e4475889d143628ac45d890104fe2efc38f86c70a5904f63408f7b200e29f4355875d0f6a389c6bc8cab09de34ec5d583b715763fd44f28fa5059904e61b3882513de27c4596881a817b02f40638024817f00245e4804700be00940a88b36817b02f45e4804702e205cc0b5837d00be02fc4488085179205c40b9837d008e05ac02f80bf112227ac05e81610da2002409c80bb0336002404c85ab1bfa0a4474d4139827229145a18bad046a111c45c807882732f24023819b02e205cc1be816b00be02fc44889eb017a09a436880090f3204d448489070b4d021604a8084826b333c19684ad196222040e78484824723b448489070b4e0acc69840bf97922f040b584d2817b2f24023819b00120094186842906d20b3c09a817102e605ac02f84271782048c45285bd017e2d041af844b017a1e5c517888b050e2a8c3cc8a671061048e0128bc9008e04d40b5805f084e2f040b081730da2002418682cf06d2066c21482f90d6e27c44f581230b320a1c5e083fb0a9e19242fc82350372111c36d4123850e2f040048bc90762112c64487090b3a04f42a7864b0c9217e411a8123159e2b545738410826b00940238bc9033610a40048135077a0efc5a082f913d604e402f815516a61ce42cb84210e1905560128bc9026a0ef41df8b4105f227ac5e0862a827300945e48135077a0efc5a082f913d627944f883b100120c34167819b0852109c5e08287176a31946448799048e395409181b9038a) (q (ReplayFast.packedGroup 6 0x113c52b86ab028a1c9c12389a50356301429f8dc5178200dc5e14035800e1fe4289894d15d22e5c3fb87eb018e0b54057804b016621fc0318205006a1fdc3f580b316d62eac1bc8a491202084c09883b480971fac57487f705aa32143fc8513129a064c123805b00b2012c57e8a2f02aa25e423b404b972e25345e085f50fd62ba43fb82d5048e1fe42898c850096016203fcbc90f9e21bc3ff403380ee2ba4012894d006501de57485370dd500ce01f8b9717921fdc3f580af040a28bc4448e0108860de4019816b05a9018e43f8ae9145e11ac29f8bc116d60d2202dc33b1a150166011893b076e2dac261404b95fa2ce425687eb000e2ba43fb82d5048e031c05781930ff2144c5c98c8506f20a4c11c86a71c4e021c07a400797921fdc3f58dab000e02c405b8e9a800f2e5c01f8bc900b2001c5e08c87142a0e340258249018225343f587f9171a2e4c64280770e5a1cbc05e84ad16722bf4296806304c200bc00289cf0e3215fc44089ab00fe2f04130802f0fd6321452b822b03ae0774094823d00b5018e21b82470526021c03140bd972e09245e4894d00b2001c5e080c1007e321c50a80770e5a0e345c68b93017a1fe4642802312760edc5b584c2817b091c4358c6f029a0af2043c261005e063c043818f04c200bc2ce81411642187c062886303b2058c11c408787a207dc0fc8239070a04b406d81d9040216ca03fc18f193901de5e48dab007e01640038b971782321c1c682490fee1fac1a8854101a22ab202cc7f90a2500fe0c38008800f008c00385c90ff21fc46d04007929a2dac41586cd1b5631dc011803f02ba25345b58dab0d9a20ac129872906a2001c363816902c2021a003cdab0d9a094c5b580bd02d2058402c894d16d6008c3668253017a130c59f8b3910561ca41a88ae10d42057403b89b512fe1ff4378867f0356001c30b8bb3017d01660778b5109f601fa01fc379040603bc27d803f0b0e01645c68108810f1b341298ae10d4220ac50e861d121a021c03b89b9044606ac378403f929a2dac366882b06f2080c07784fb0b0e00fc16c405982ba25345b580230e521cac3978437138e080c0778a1d09f62f5c2c38b3900b1061e01180f68097007400d8bc10146012a0bec009005e0664137416f9ef61a04536416797822c2a0b1c12d070902a65b780a9113905765b58ae703f905664018cf4826b171c0118135033a2ea45e585d504c2094414886d1089227b44e682aa819b3c945bd80cd0266046a09ac13516de008c5e54143826a008c5e58b6e826b27cc4f680230d822f2c0b341218ef6270208dcf7b0d02050a03bc9b700ee349c20840e58e5a1ca45fa40cf9eca1a04144401581ca033c00a816100462f2c5de8b6f015e33a450b829102362e7c355844502d207041f181d08237033c0118bcb002a2ef40b080af19d2207c5e040e582c211141d140cf804631c45e5402d8ebe2dbc51f4015804a0024011802d089a2f2c4b080cf148a2dac2618b97024238cc44b8a71111200540ac8e18805b00540118bcb12c22e7c3158bc0802b0094226801502c21b7200ac0150b8e011c02f845b00120584011824917961cd462b8a4516d62ffc0f18c6501c90056023805f08b60094004825f02c2008c5e58a4512c206e408d8717005a065c09a8c81002a247a08dc02317962dac0048a4502c2097c5e0811b0b76288c00082871746092c7074083888a04ac041893882ab0de4359824682a703742b18d7e829f16641bc8b48827b1dbc5e5410b82162f2a09ccb43175904de7fa8118826b066c5e5819d16de03c2093c59116de084a08ac3891b1901f65b7807c810b098412a407d89d61a3a03cc1bf082100a636886cd049900564fd8949005201f404280fd0002049c4fd8949005201f404280fd0022005422580790da21b345024079822a01e43948ccf095a2d0c5a78b4b0702066c37e8b791755049e5e58b43175a26942b680790ae6223a08ac07d0a9a26dc1bc823515b206e452e8a5b131900a64fd8085129203f404a80990a3e049c5e581351bd6269413080290142348c08a86d100f229a42a68813101a17ec29b871f0aae08440ff841080532f042dd8028826b004400a844b1051049e000821b08c634f411c888f144902164a480fd004a02144fd802317962d0c5228bad134a0bbc1d3844306de1b4436d8ae90372333c28f82ff065d046e5b58a45178216ec51182871c1e14cc63282250522063c0f8402b80561a7207ec3a713ad031e023805e81530de405440bf81fa08e205ec3b71526337203cc5fd0c0229a2011cd490046011c03c805f18fe009203cc023179201e418c831b150200242af8b3680f3008c02380791122017c63f802480f3008c05e80090cfa066c5e480bb017e2e7c1468079018e04d46fe8c5305221aac08d872d0e4a1bbc09b83508237031c03c8023179202fc1468009026a314c68689490236021405d8ce70336049a09bc9a90d0a332a09ac0c700f2008c5e480bf051a252408d80850176339c0cd800919b22ec4093c7990269031e01180250da2031a03cc0230176339c05e80090cfa01e4365888f0dc61b8469e814e80f3008c05f8bc9173e0a3408d8009010a02ec0cd8079013216ac6fe82911d3501e6011811b1792049c05f828d088e22e44a48079001225240428a5b05a104d609a8b43199d) (ReplayFast.packedGroup 6 0xc640188dc501021ab4223879f0002073c02388030a4a06a2023c44716fa31b47448047138a148c453809b0dd502a65cf8bc88137044c47e8901033e06ac23f407982ea194c38640478312091c43580a880630c6401a80091a9200040e780310d9a079c0b286aa80630c2c18c8047031200d40048ff51a9206e403d8081039e071403c8aeb1cda030c5178a1f1456286c021835b141e026c0558bc9195a00c406740ab86f2236c0558212818706245758e6d09de2f243588e0b00123fd434081b91eca3dec60f885d009e24f40188321019e3a2c0f38df71afe110c0178e5f056a06340528d5305860fb472580c31c8a346c0c180cc80f32f241858319008e062401a80091fea35240dc80810002071460b86db088e110c06780d5145e307c42e89a50a6e39b44e28523064623ec45386ed00f206ac45781750e1903560e2808106320c2c01a8009039e0dd404d81890372000402b88a7020e03540c481b90a6e39b42918cd911fe23ec2848079136225e434740d586f2227410988ff1456286c05540cf9c1637dc15a8e65058219d478886b11e4a1a047b28f7b1ce632b41908e8b03ce35fc01785051cbe02946a982c31c961cec68d8d51047e267437f88c91a320a941928f830242033c17140ab920203ec39080bf018a14b204dc18903721a7c35280570e1a165c10983791cda23fc47d81aa808f00d400481cf1a920e3404d8375008e208c04086cd063206e40e28189139a01bc02b89071cd9026e023803501020c645e4814f001101be02b89031139017e34f89cd0e521c842a08917122201ba02ac50900aa39b4435824705ba060202ac90702b5011e04089d70d56352401a800903ce0c6400081cf02ca2f246a4803500121aac18581cf071a337c130831900f602040e28273008e017c2f580550c021ca43968379024e212a02ac2d900ea067404d86ab05b212b406a812d07ba037441882910012150426a805501fe1094055853d09922f2a06ecae90e41035600482a9088e23946cb81b107be1c842308541083e135202fc0350a4a0c2c18c8047018a02fc256800904e61aac0e78d49071a337c0f38e5f04c200bc7458ff50d0206e47b28f7b00f602040e2804901ca0e047d28791190e313c78880d500be111c71181d903ae06743d389a5120627da02fc02f1c96382c1738df7056a39944b28d2508f625d460681550c6a388c6bf8d9701ba02e40d884611866089c17282f680931bb43798447025a0552023c035001209cc355830b039e35241c68cdf03ce0c640dc807b010200040e2804712b21aac0048261037217ac406860110260d144c889a505b201d4419819d08221b1404d8ae11ce214f439040478092071418581cf1a920e3401a800904e61aac03d80810a32011c394872d053d012608386c51ce2165c04d85730f4a17a40a5804780121bb416c844711ca0f7c390854103621b6c26a8461083d00d66a4830b063200040e781c516ce00d418c8d4900922f245cf80f6806b2f240238139006a2d7c5cf819d020e0bb402f86ab071a1b3c28c8cdf12b2269453488e305b10126185831916ce06e400081c50286041c362878f0ae60122066ca470dfe03320a1c8a7028501e660f89a5041e01e440e822118e61c8457188fb124501e631089d10fa21c7c1238aef11f6155c03c89b0828707446a486cf17920c640e9853d03a235243678bc9063206e40e781c502860dc429e80811a921b3c18c81b9039e07146f38a630f2206840e681890f9a2bac60b8cdb0fb21f220a1ca1704c209443e4819d0286176c3c881cd031217ac66d41d383a635dc07b41d395ae147468680d683a30a4429e83d8839f071405d862b178107266fb80dc8383070418f41c5863a39e20d0ca2f13ce0d6a0a7cdab0d9a208c1b88443038a053c5e081a1190d053e5878a2d06aa053a0e2caeb0db5070e5408ba8805f00bc02341c180461c1201bc037179506fe0198bca800f001c5e540a981522f2a06bc0d71795053e0a78bca837b25345e5413982722f2a027c04f179506ee4e38bca824f049c5e5407d80fa2f2a0dccb6f179503d607a8bca836b0ddc5e541b384662f2a08ec11d179505960b28bca82ef05dc5e5409181222f2a0d7c229179506b64048bca83571a245e541a798e22f2a0d2cca5179501260248bca83471e1c5e541a18fa62f2a0cdc4771795064e2c08bca83232ffc5e5418b958e2f2a0c4cc491795061e4a68bca82d32ca45e5416383262f2a0aec32f179505563858bca82a3343c5e5414d84362f2a0a2c3f5179505062b58bca826313dc5e5412989be2f2a084c3cb1795041e2758bca81df0f345e540db949e2f2a062cb39179503065808bca817f2cfc5e540bd96322f2a058c7631795021e3b28bca80ff29145e54077949a2f2a031cb931795016e5c58bca80b32ba45bb8342808728b42f28042809734640b74037882211da019c023006600dc0c98b6b0c0a2944083403f904e054201bc1930fe2326a01ac0f7001100ce5cb87f70fd61fe45748077006602bc01a8a15129a144c03f82d506f211dc517835a806b01dc01a80330fee1fac057807715d21fe44a6851300fe0b541bc85cb08ed00d65748bc90fee1fac3ee8c85006a00dc003894d016e21ac494806310da00fc5e4816b04921f3c227859d11a60624216403f855e002201bc03f0f9e))) (q (q (ReplayFast.packedGroup 6 0x5d2026c163027500e600481730196129a002c00900560d3c01c8005020a05cc008825b001a02840b682610296093c02680090056038406885f4809b129c29580c90bea04f451780e301fa269418180b5080632b407f804f073231742ab4039801205cc050803901c2037c026814d0409013600480a10ab100ae00481730022003405082610056052c1c6824f013d00ae008800d029600ac00481730142098412780f6805700242cb804d02e60044050826101da00240068011029602a40048169143e05cc130824f04b603f41ce815f01d604f402d814300a6085c01540ed822e00e409c820501da2e8a08bc00902e6096c0508261049e03f41ce815f001205cc12d80a104c2093c07e83a3088e0034008814b0b2e03fc447816280ef05b40b480d5022e01dc06740ff801204f4050816d02d22574736885d048e28bc2e5886b00f603fc425414382e62d72015c009143e05341308169114a227c015850e81ff17f428440fd8122050c46080fe809b0024026828b014222240b6816901f9062600081650d55061e686869f02c9027e004881f01ee167404f414b8012067406c81c281fb052c26c40e7801203f4402407188a20ab411b404981de005e0048071067e08dc42b80e70091004e0048013002e065c0e1412780120534093813502da28bc1a98b370a26052411c8265029e2dcc4458797123e070a0c1c0090f262f0a0c0c00901420a3c2ac41799afe02e20bbccad1d2104e63668cad029a028e0048139014605a41028ae9027a01e420640ef8012004400b889281d32224077823901ba03a4480885e81d3072c27f86fb120a2842044c08d0112022c29c8d428043247c128401d8042007415b80e88137008c04d40b3804602ca04cc023013105d601181be82c7008c0b14033804600cc5e54037804600da06bc02301ad05b601181bc809f008c0274137804604da08fc023023d014e0118053179500b6011802c822f008c08b407d804601f208dc023023505a601181b881eb008c07a410b8046042a08ec02302390466011811881e3008c078410d804604345e54165804605920aec02302ed0246011809082b7008c0d74155804606b20a8c02306822f2a0a7c0230355053601181a68297008c0d241498046068a0a2c0230335050e01181928283008c457413f8046062a09ec023031104ee0118e168273008c0c3413380463682098c02302d104be0118d75179504a60118150824f008c0a6412380461afa090c0230279044e0118144821f008c4e5410980461812083c023028103fe01184cb179503de011813081df008c09440eb80460422072c023020d036e01180da81bb008c73840c580460312060c023018102fe01180be817b008c05e40b1804602c206cc0230855021e011808680ff008c03f4077804601da06ac02316cd033e01186c480b7008c02d40cd80461a3a063c19d031e1e8204bcc751ef6025a061cf65186602ea04bce4b057e267433a8096813f027c56540819fea3aac0b680eb0101026e0dc842b1c6a026a05dc681150d02567bd8094816f371c0ea40b3967a31dc12981ba80d301a46bd40ab8d0239da025cf65009502664b989870d1d025e6e382b8812b076c3404035914a143a012cabb0d62346a004c0091112008c5af8035012e00d404a8023179200940b58ae90da22cf41ca88890a7a169c6ea4097812e04ec0774097812a00240118bc9004a05ac57480c70da22cf41ca8097012a00240118ae916be2cf41ca807f111205e45558ab309fd025e11c8c5b12122a645aa4035806a2f0404a8bc90012008c012816b018e2ba43688b3d16ce28bc50f89170bea043c2d38a0f199d00d604a800900462f24012816b15d2031c3688b3d16be0e5403f8889145a2fec01a812304a623543cc867d0276325450840958012008c5e4802502d62ba406386d102c22d7c0ce809511d62ccc2d5829102f237f42de8097004600245e4802502d61b440b085ab15d223ac5af819d052202ec6fe4097978228b43248035024634cc14e40258012008c07b80250156009428f8099012e00240118b5f033a03dc5e085350c9202cc2de84e317de135a059c025178214d4004802301ee2d7c0ce8ba08157280c05d83e2804b00240118b3d16ce009405580b3145e28b450f8bc10bea283c1b48cce816702ac1bc8023111206ca055cbc9004a0024011807f1566110c40583a302b9026e59e8a2d036902060e0802303dd01ee4fc8c9280f302cc04c80b7145e2172013c7b5004d01ce13080d8805b00b45e5406380460642024c199165d011e01785b6807f01cc0994035811602342da853b0112223c0918af4806300d45758031010220ba01ac03101021e7c03d8035008e12b40188bc90bc60c6404d830b010200040e280ab007e01ec01a8047095a00c45e485e301020c6404d86ad088e0624024403f807e018c32987ca80c710ac0dc86050d5a111c06280bf0186148c0318079033d030e35684470312200c2928a0d1b3e06a44c2884a80c704bc50d813e8093018c06280bf0002194c40185251b3e1f5c43581a90092091c0a4813e815701ec01a8047095a00c45e485e30102026c35684470002271405585250ca6200c3eb81a881570c640c48035001206e40e781c51856340c44e40a9826a2f8204dc0311a922e7c5e440478062352405486cd038a) (ReplayFast.packedGroup 6 0x5a400386ab15d20f8c120400387b214f406e40018002000c0028015023a00140008003002a05340098443073a002c48f803105620a9c5cc83e90db500562218017070e0062009c0010886000c0028b3700260e746ef80168027002406a8001003a233c46688cb000a02840b68169002a004c517812710ca0e640a481868027002400a814d002600140008371003a233c46688cb014205b41308361036e00c4094891f005234341cc401d8002000c0028443003a2b5c59b839d1bbe005c4fc8525114a239a00ec0010006001400e80010886000c002839d1bbe005c0a68009073a000400280a10016247c01882b1053613a41538a2f111600d200ec11d0033002435580a1002e02440b2401780120dc40508261154a00c457480a3123e01d4587400b801200040018443073a377c017801d04e60dc4050816d04c205a403a82510082090c036807303c20b6c170806107be0454499400782aa14f41ec4003800200240c18b9f006205346224001801200040198e7e8003002400280a1005e392c72f8e0b000e005c0008291104620c440e883313b23a2c53d8d7f1bee072401889c3017202946a98023074e00247928675005e392c705800b1e22141439d8969133a02dc018805d0d0205b43588f7b027a025c001867502da05a44528fa501de012c5ab83370055000e02b80251ce624b437f82a5038e3e0c19a8337005a2cac7d280a900b600da000c0190002165c0b180e501ed000609e816d0002228c386888f0d4a381c60f890111fe1342000c009000a005c00c8021000604f40508261000204f40b686a50d961eac16c8e07139a1cb4397872b10d6307c43e8929136e1bdc46d821f0416189a000c2390002218c48f8029139a0e6450688d8805b05b40b4802b8102043a012c8d90daa143a011c9f91cc500860b6816900ee09942cb81850426002456b887306f20e3c291811f022200c411b4019802e00640048513114e1b3c28e816d02d22b5c07887f901ae34346f989cc8033002400380050a26028400187f900320a4453d803100ba36ba00cc53d07b1005e00480a104c2067403a801702920fac05e8002802f039429e83d8800f00240508261000e067406c80b1010e01d4014870d139a04f40104007801202840178261003212b406a80030182001c132819900ce01d401481d9027a273409683eb011e1c3411c80d30041001e004801901aa000c060800501420e340038451002e0d3c01184471b4a23946ef809305ea1354097402380120014050838d00f603540018007046e00c444881350a26279c22880bf00120004050816d02d204f43db8189128200b402f881d121d0066004800502da05a465780cd000e21241c58019001202841c6807b02da05a422388e51bbe01ac09e805f00dd00666cf8019000a05a40b68caf109203340038d9f10ea218c011800901420e3403d802f04c205a4132819900ce223c03a81e1027a0154291809c804708dc018889113be047200cc87510c60064004816d01420e3403d826102d209940cc888f00ea04f41098055139a148c07d4019846e00c41658dd31121005e11b803100e1001e0098023000d000e0048017033a028413080d904a219d40098e8b000a00a403a80870162000c6fb80a9027a1c344e68fa5004201247fa802f1c96382c0058f1105ce0ad47328cb90e6634944ba8f2518ea02540ab8f651aa202ec5ab80190055008600480a1071a01ec46d83e280333fd4788802f1c96054c4ce804b0231005e002800300321b440b880250076002428e8fa502d204241d58df7014204f4453803d001204f40b4816d019a02841308f6513060264077801702ee008201ec03d071a01ec02b805511ca017a01ecff50cea00bc7258e0b00163c4417382b51cca32e4399808d011601144ba8f2518ea02540ab88a71aa202ec5ab813702de34a40a98e8b02e900ee0b48109007600c45408265026500ee00481710d023dec7d286d1075600bc7258e0b00163c441738df7056a399465c87331cbe22347fa80a102da05a44488737027a224c339835900ba3d9403c8a15148e055c01d8001005a208c4188e8b1afe34940e48d29018605bc5ab81368077002436880a102da09840b4891f150201d413280670dca1384703402d827a05b40b489cd1c0e015c44e86a51cda08e447d814e804b02a40044019803202a40044019801205a40178e4b1c16002c78882e7000637dc15a8e6519721ccc72f888d04e63fd4050816d1f4a006407780310b4a3d947bd88911ae219cc21d86810e6e01e41c8813d148e269411381571b0a354405d8b57026e05bc69480251896354c0568e8b013635fa00cc00901420984127816902120eac0b680cd018a12b4001802f000a247c6838e2104ae00a41478019088e00b4004891f02d205b406684ad005e098403381d9025a0562016c237032a0494357845f005a1ea42ce8231117609e41c480f301ea2bbc268401982d204241d5842e8007002400280a102da00bc130816902c2018c222812b049e033408484ad075605f404189390b4a247c5dc8029008e00ec03486af000600f401687a9040205fc2ce807902620062022c02f1c96382c17386b1056a396c65c8d250f163a2a01cc59d0d560a640288631008900ae0b6804c800b013c0158005029a00e406f8302807300e4015404f973e)) (q (ReplayFast.packedGroup 5 0x2f04368829115d228b4059400180022f040ad8001178220c40b48a2d0b3205b4001821307f6001434f863f02ba16d2002c00900022f04057883102d2031c0a3844917521b44703400380022f04418816d02d2036409f8a2d02ba059c3fc85cd0c7205ec0a04001979200045cf803280030024005800104ea02840b680030522208c05a8a7b0062017402c4003800a1aac4448ae9000209d40b68169021a044c1ec80030a6e14f4508824709fe03a448086cb004d001600480a104c2002c0028007123e01d40b6888902d2010c135814f028a1aac57480290006381c0fa8a10801700245e4800104ea0284130800d04b6003c008817300160e8c43784470886093c004816d02d2222435583d9021a044c2a0853707320544053824703d613fc295890111c1002e0048bc902e6096c0508261049e03f2002c0091792000413a80a102da09840a68015095a005c005825105220a2c5d486d1003227e400980f910d600141ce8052802705b445588a9002500662548014802727bc03e400b802e002c452816902da0054256819d019a033c1d5800104ea27844f3862906b9002e1c6800902da00542568169033a033c1d58bc90362129425080db019a042c355814d0142098400986d11c9e223c0c0824f020e040400580c68027002401780011736053474580171e222f240b4816d002a12b40ce80cd021606640cb80e7003a033c2548e5f1c963d946fb82b51cca223462580211afe02e437f803f0026002400a802f02da12b40b4819d019e01fc25480171e22397c725800117361c3c0a68e8b0a0a2f24066810b1c160b9c7228d2512ea3d940cc819701ce37dc15a8e65111a312c61980ab0036007c68f8ff5075606042308a810db60f3c08d90070062277a009c00902da00542568169033a033c1d58bc90362129425080cd02161aac05082610202008c0048015005e05b42568169033a033c03f84a9002e3c4472f8e4b00022e6c387814d1d1614145e480cd0216382c1738e451a4a25d47b28199032e039c6fb82b51cca22346258c331fea24c400e83ab0036007c68f8a810032401c00982c9079e00c4153402397a6093c01c80c68043041c04480dc803b397c0178e4b1bee0ad4732888d189619a437f84d302f100667b280ab1a32046a00bc015095a2f240b68169002e00245e4814d000209d4050816902d60f8c1ae4017802e06746578b5c802f00240a680850012005425680a102da09840b4812100ea048c06680870005005608e8bc9073a05a4000827506ba27e44528103125e104c4898c2c80272f2422d806507661b6a005c58909a100060008bc8800f00240188c44800b) (ReplayFast.packedGroup 0 0x17500020024057818f04c22c4c0f3824d04a2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x48000a0a0000080a0002000000004000020084004000820000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x48000a0a0000080a0002000000004000020084004000820000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x48000a0a0000080a0002000000004000020084004000820000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 59, 74, 86, 91, 101, 122, 157, 173, 175, 183, 205, 207, 213, 215, 231, 234] 0x48000a0a0000080a0002000000004000020084004000820000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
    exact (j9.mp hpred)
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
