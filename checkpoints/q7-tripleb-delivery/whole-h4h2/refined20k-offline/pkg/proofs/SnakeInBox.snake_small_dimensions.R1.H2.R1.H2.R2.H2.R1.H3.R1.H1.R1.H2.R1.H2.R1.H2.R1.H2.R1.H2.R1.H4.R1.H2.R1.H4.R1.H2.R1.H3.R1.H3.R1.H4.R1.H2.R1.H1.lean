import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1518f2)) (leaf 0x17a2e45a835)) (.fork (leaf 0xc21642a849) (leaf 0x20238440861))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1f23646a859)) (.fork (leaf 0x14224447889) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xfe1bc35867) (leaf 0x124898))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1f63cc698b3)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1fa2f45a89d)) (.fork (leaf 0x1ca19431825) (leaf 0xb8569236))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1da3ac6586b)) (.fork (leaf 0x13a26c4681d) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1c2344668c9)) (.fork (leaf 0x1ee1dc33857) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xb615429813) (leaf 0x5702e)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1488e0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x2b5)) (leaf 0x1822e45b839)) (.fork (leaf 0xc217c2d81f) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x16e27c4c897) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1be3446788f)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1762bc568ab) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1aa324628c3)) (.fork (leaf 0x1d61bc3686b) (leaf 0xc8589310))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1e23bc738cf)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x11e23445883) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1822c457891) (leaf 0x14c868)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(pinD h 56 1 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(start h 2 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x181efc2a8)) (leaf 0x16e2cc4b837)) (.fork (leaf 0xc21742d81d) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1a626c49883) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1da3346288d)) (.fork (leaf 0x1021c437831) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x1ce19c31847) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1e23b4758e5)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1e634c49853)) (.fork (leaf 0x2022043f879) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x15222414809)) (.fork (leaf 0x1de2bc5382f) (leaf 0x15d6b3564)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1762cc5583b)) (.fork (leaf 0xce19431823) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1b22844c889) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xea1942a835) (leaf 0x1298a2))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1d62ec5588b) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1ce35c648c7)) (.fork (leaf 0xda1ac3282d) (leaf 0x122894))) (.fork (.fork (leaf 0xca15422843) (leaf 0x114a27)) (.fork (leaf 0x1c22844e899) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x19a2b44888d) (leaf 0x103e00260))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xea1cc1a833)) (.fork (leaf 0x1762d4598a3) (leaf 0x14e86c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 59 7 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 105 [121, 73, 41] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 13] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x17aeee2a4)) (leaf 0x1ee2e45b8b3)) (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1a22c448889) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1d633c6588b)) (.fork (leaf 0xde19c2782f) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1131a5) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1822fc5789f)) (.fork (leaf 0xda19422825) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1f63ac5586b)) (.fork (leaf 0x17a2844e81d) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1ae35469893)) (.fork (leaf 0x104a07) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x17e2c4578a7) (leaf 0x159eac292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x17a2ec598ab)) (.fork (leaf 0x10aa13) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1d239c638a7)) (.fork (leaf 0x13225c4a889) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1de33c6584f)) (.fork (leaf 0xea1cc32835) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1d62b45588b) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1ca354668c5)) (.fork (leaf 0x1d61ac3182b) (leaf 0x121812))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1de3ac678af)) (.fork (leaf 0x1822844f89d) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x107131) (leaf 0x1b235c63857)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x7e0dc17827)) (.fork (leaf 0x1822c456831) (leaf 0x165ec4586)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 57 7 (by decide))⟩,(up h 91 [92, 89, 123] (by decide))⟩,⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 93 [94, 89, 85] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 3 (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1887092ac)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x1ba1742d81d) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1e61cc31853) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1622a452889) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x18e31461883)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1be2844f897) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1aa34c4a855)) (.fork (leaf 0x18624c41803) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xea1541a815)) (.fork (leaf 0x1622bc568a9) (leaf 0x160eba296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xd619c31823) (leaf 0xb4561234))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1762744d88b) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1a233c66891)) (.fork (leaf 0xfe1dc39857) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xe214426811) (leaf 0x2023fc778df)) (.fork (leaf 0x1622b45288d) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1b232463889)) (.fork (leaf 0xda1942682d) (leaf 0x123896))) (.fork (.fork (leaf 0x109145) (leaf 0x1ea3cc69873)) (.fork (leaf 0x15629c51883) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1f23646b899)) (.fork (leaf 0x19e27c4888f) (leaf 0x106e06262))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xba16c2684b)) (.fork (leaf 0x1e62dc598a3) (leaf 0x16fed829e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(inc h 61 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1776e75cc)) (leaf 0x1ea2d44a835)) (.fork (leaf 0xba16c2581b) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1c23746689d)) (.fork (leaf 0x16224446889) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x19e3346584b)) (.fork (leaf 0xfe1bc3582f) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xd212423809) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1141bd)) (.fork (leaf 0x1ca1a432845) (leaf 0xba56d236))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1de3ac6586b)) (.fork (leaf 0x17a2844e895) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1e234466891)) (.fork (leaf 0x1021e434839) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x2102202402803004)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1576a7290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x2bd)) (leaf 0x1722dc4c839)) (.fork (leaf 0xfe17c2d84f) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x19e32c6388f)) (.fork (leaf 0xfa1d439865) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1762b4558a3) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ca354628c3)) (.fork (leaf 0x1d61bc3584b) (leaf 0xca58d240))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1de3ac738af)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x19623c45883) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xee1642b847) (leaf 0x7a0d416825)) (.fork (leaf 0x1e22c457831) (leaf 0x164ec2582)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(prev h 56 7 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩,⟨(up h 45 [46, 37, 13] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(bitC h 29 1 3 (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(start h 6 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1857032aa)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xfa1742d84d) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x2023846f8a1)) (.fork (leaf 0x16a2644a893) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1e61dc3a873) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1f23d4728d5)) (.fork (leaf 0x15229c52889) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x2023045e8b1)) (.fork (leaf 0x1ce1bc33847) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1da3ac728cd)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ba35469895)) (.fork (leaf 0x12622c41803) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xda1341680d)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x15e6b5568)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1f62ec5583b)) (.fork (leaf 0xe619431843) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1d239c72869)) (.fork (leaf 0x13e2744d88b) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xf21dc39837) (leaf 0xeadce252))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1622b45582d) (leaf 0x14f69752c))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1ce35c678c7)) (.fork (leaf 0xe21b43282d) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1ee3d479873)) (.fork (leaf 0x14227448821) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1b235c6a899)) (.fork (leaf 0x19a2b44680d) (leaf 0x105603262))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xba15426845)) (.fork (leaf 0x1e62d459893) (leaf 0x16ced229c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(inc h 60 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x17e6f52a6)) (leaf 0x1ee2e45b897)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1c237c6789f)) (.fork (leaf 0x1a625449883) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1da344668c5)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1f23d4798b5)) (.fork (leaf 0x16e2bc548a7) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x17a2744a81d) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1e635469853)) (.fork (leaf 0x1021fc3b85f) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x14620c11803)) (.fork (leaf 0x17e2bc5582f) (leaf 0x15b6af292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1f62f45d83b)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1422644a889) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1de37c6784f)) (.fork (leaf 0xf21d432835) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1d62ec578ab) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1ae324638c3)) (.fork (leaf 0xe21b43584d) (leaf 0xce595242))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1de39c6786f)) (.fork (leaf 0x1c22844f899) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1ae34c63857)) (.fork (leaf 0x13a2344580d) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x168eca29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 58 7 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 93 [94, 125, 29] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x18bf102ae)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1be344678c7)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xba1342580d) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1d22c454889) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1a631c61883)) (.fork (leaf 0xd219c32829) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x10613f) (leaf 0x1da394668ad)) (.fork (leaf 0x1be27c4d897) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ba35462855)) (.fork (leaf 0x19224444809) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1622bc56831) (leaf 0x161ebc296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xe61ac31823) (leaf 0xb6565234))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1de3b47586b)) (.fork (leaf 0x1422744d895) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1a233c64851)) (.fork (leaf 0xee1cc2b837) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x85)) (.fork (leaf 0x17a2b45282d) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1d232462889)) (.fork (leaf 0xe21bc3584f) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1f63dc79873)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x1c23646a859)) (.fork (leaf 0x19e2bc4788b) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xba16c2a853)) (.fork (leaf 0x1e62ec59893) (leaf 0x172ede2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(inc h 62 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 90] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x176ee65ca)) (leaf 0x1722d44a835)) (.fork (leaf 0xf21642a819) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1a224447889) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1d633c668cb)) (.fork (leaf 0xde1ac3382f) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1f63cc59873)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x17a2b44e83d)) (.fork (leaf 0xda1a432825) (leaf 0xb956b236))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1f63bc758ab)) (.fork (leaf 0x17a2744d81d) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1a233464851)) (.fork (leaf 0x1021e43b875) (leaf 0xf15db256))) (.fork (.fork (leaf 0xe615429843) (leaf 0x6d05a)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1566a5290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x2b9)) (leaf 0x1722dc54839)) (.fork (leaf 0xfe17c2d857) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1de3446788f)) (.fork (leaf 0xf21d439855) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xda17426845) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1d62bc568ab) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1aa334628c3)) (.fork (leaf 0x1d61b43584b) (leaf 0x120890))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x15623445883) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x1422741081d)) (.fork (leaf 0x1e22c457891) (leaf 0x1646c1298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(prev h 56 6 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(filled h 44 (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(start h 4 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1558fa)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xfa1742d855) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x2023846f8d9)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1da3746684d)) (.fork (leaf 0x1021c436831) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x2023045f8bd)) (.fork (leaf 0xee1bc33827) (leaf 0x11e88c))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1e23b4758ad)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1b2354698c5)) (.fork (leaf 0x2022043f841) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xea1742a845) (leaf 0x7a0b40e80d)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x15deb4566)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1f62ec5983b)) (.fork (leaf 0xd619431843) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1d239c728c9)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xf21dc39867) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1f63cc758bb)) (.fork (leaf 0x17a2c4568ab) (leaf 0x14ee9628c))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1ce33c638c3)) (.fork (leaf 0xfa1b43582d) (leaf 0xd159b244))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1822844e891) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x15a2744680d) (leaf 0x131832))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x1722dc1c837)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x16bed029c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(pinD h 60 1 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 96 [95, 94, 128] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1538f6)) (leaf 0x1ee2fc5c8b7)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1ba3344e85d)) (.fork (leaf 0x12e25449883) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x19a32c6288d)) (.fork (leaf 0xfe1bc2782f) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1f23d4798e5)) (.fork (leaf 0x16e2a4538a3) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1ca1d432845) (leaf 0x11d80a))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x13a2544681d) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1e6354698c3)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x11620c05803)) (.fork (leaf 0x1de2fc588af) (leaf 0x15a6ad292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x17a2ec5983b)) (.fork (leaf 0x1021842f859) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1722644b889) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1be33c6384f)) (.fork (leaf 0x1ea1d439835) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x2023e4748b9)) (.fork (leaf 0x1d62bc558a3) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1ca33462845)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xcd593242))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x14227c4e821) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1b235c4b857)) (.fork (leaf 0x15a2744688b) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0x620bc1682b)) (.fork (leaf 0x1622b448831) (leaf 0x1686c929a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x15787e)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xfa1742a81d) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1d2394628a5)) (.fork (leaf 0x1aa2744c895) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1a233c6588f)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xda13425845) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1d22a452889) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1a631461883)) (.fork (leaf 0xf21a433865) (leaf 0x11f88e))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1e23b4668ad)) (.fork (leaf 0x13e26c4b88f) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1ba3646a895)) (.fork (leaf 0x13224444809) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x13e25c0f817)) (.fork (leaf 0x1622bc56891) (leaf 0x1616bb296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x17a2ec5689d)) (.fork (leaf 0xe619c31823) (leaf 0xb5563234))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1f23a472869)) (.fork (leaf 0x17627c4d88b) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1c2344678c9)) (.fork (leaf 0xee1cc33857) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x2023fc60881)) (.fork (leaf 0x1da2f4588ad) (leaf 0x15269d28e))))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1a232462889)) (.fork (leaf 0x1da1b42682d) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1f63dc798d3)) (.fork (leaf 0x1662ac51883) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0x1c23646a8c9)) (.fork (leaf 0x15e27c4788b) (leaf 0x10760740c))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x1a233c2884f)) (.fork (leaf 0x1e62dc59833) (leaf 0x150870)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 89 [91, 121, 25] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1528f4)) (leaf 0x1722dc598a7)) (.fork (leaf 0xb614c2581b) (leaf 0x2023c440871))) (.fork (.fork (leaf 0xea0f41a815) (leaf 0x1ba3546689d)) (.fork (leaf 0x16228448889) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1d63346588b)) (.fork (leaf 0xfe1bc3384f) (leaf 0x12581a))) (.fork (.fork (leaf 0xd216424809) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1ca2b452825) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x1822fc5d89f)) (.fork (leaf 0xea1b432825) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x1f63ac658ab)) (.fork (leaf 0x1422744681d) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1ae354698c3)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x2402803004003004)) (.fork (leaf 0x1622bc558a7) (leaf 0x1498e2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x63e)) (leaf 0x1822e45a8a9)) (.fork (leaf 0x1be17c2d84f) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1de3a473867)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1be33c6584f)) (.fork (leaf 0xfa1d439835) (leaf 0x1288a0))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1762b45588b) (leaf 0x1458da))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1ca334648c5)) (.fork (leaf 0xd618c2582b) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x14227c4e899) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1be3646b857)) (.fork (leaf 0x19626c45883) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x15a29416825)) (.fork (leaf 0x1622b454831) (leaf 0x1656c3584)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 91 [92, 89, 83] (by decide))⟩,⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 58] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 50 [54, 58, 18] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(finish h)⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x15687c)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x1ba1742d84d) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x2023846c8a1)) (.fork (leaf 0x16a2744a893) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xee1cc31833) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1722a453889) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x2023045c8a1)) (.fork (leaf 0x1ce1dc33827) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x14227c4d897) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1aa34c62895)) (.fork (leaf 0x18622c41803) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x7a0d40e815)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x15eeb656a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xe61ac33863) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1f23a4738c9)) (.fork (leaf 0x13e2744d81b) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1c2344678cd)) (.fork (leaf 0xf21dc2b837) (leaf 0x12a824))) (.fork (.fork (leaf 0xe214426849) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x17a2b45582d) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x19231c62889)) (.fork (leaf 0xfa1b43284d) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x1f63d4798b3)) (.fork (leaf 0x15629451883) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1c23646b899)) (.fork (leaf 0x19e2444788b) (leaf 0x105e04406))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xbe15c27847)) (.fork (leaf 0x1762dc59893) (leaf 0x14f8ee)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(pinD h 61 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1548f8)) (leaf 0x16e2cc53897)) (.fork (leaf 0xc21742d855) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1be35c6789f)) (.fork (leaf 0x1a625c49883) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ba3446684d)) (.fork (leaf 0x10c16f) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1ce1bc33863) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1e635c69893)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x12222408809)) (.fork (leaf 0x17e2bc5382f) (leaf 0x15ceb2294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x17e2ec5583b)) (.fork (leaf 0xe619c32863) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1b22644a889) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xfa1d432855) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1d62bc5582b) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ae33c648c7)) (.fork (leaf 0xfa1b435865) (leaf 0xcf597242))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1c22844f891) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1ee37c6b857)) (.fork (leaf 0x15a2744888d) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1622bc1882f)) (.fork (leaf 0x16e2d459893) (leaf 0x1696cb29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x18ff1862e)) (leaf 0x1822e45b8a9)) (.fork (leaf 0xc217c2d857) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x13e2644b893) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1a233c6384f)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xe21a433849) (leaf 0xc758730c))) (.fork (.fork (leaf 0x10b13f) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1be27c4b88f) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x19226444809) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1822f45689d)) (.fork (leaf 0x1ca1d432863) (leaf 0x11b806))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1f63b4758ab)) (.fork (leaf 0x17a2744d895) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1e234467891)) (.fork (leaf 0xfe1dc2b837) (leaf 0x12b826))) (.fork (.fork (leaf 0xb615429843) (leaf 0x87)) (.fork (leaf 0x1da2b44682d) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1d234464889)) (.fork (leaf 0xe21bc3382f) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1b235464859)) (.fork (leaf 0x19e27c4780f) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xbe16c2b853)) (.fork (leaf 0x17a2d4598a5) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(prev h 63 7 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 90 [89, 94, 82] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x176ee62a2)) (leaf 0x1722d452835)) (.fork (leaf 0xf21642a849) (leaf 0xda1ac32863))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1b23544c859)) (.fork (leaf 0x16224447889) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x19e334658c3)) (.fork (leaf 0xde1ac3384f) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x18e15c23843) (leaf 0x1f63cc69873)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1fa2f45689d)) (.fork (leaf 0xea1b434865) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1e2344668c9)) (.fork (leaf 0x106a0b) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x6a054)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x155ea4290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x2b7)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xbe16c2b84f) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1ae27c4c897) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1be3446784f)) (.fork (leaf 0xf21d439865) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x15e2b45588b) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ca324628c3)) (.fork (leaf 0x1d61b435863) (leaf 0x120810))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1e23bc678af)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x13623445883) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1822c457831) (leaf 0x14c8e8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 56 6 (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 99] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(start h 3 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x15587a)) (leaf 0x1ee2dc4b837)) (.fork (leaf 0xba16c2a84d) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1a62cc49883) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x19a3144684d)) (.fork (leaf 0x1021c436851) (leaf 0x12681c))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1ce19c31827) (leaf 0x11e80c))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1e23b4758cd)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x2022043f861) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x19222424809)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x15deb4294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x1f62ec5989b)) (.fork (leaf 0xe61ac32863) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1b22e44c889) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1ea1d432835) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1622b4558a5) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1ae33c638c3)) (.fork (leaf 0xfa1b43584d) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x2023c4748b1)) (.fork (leaf 0x1422744c821) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1c23646b8d5)) (.fork (leaf 0x19a2b44e88d) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1762d459893) (leaf 0x14e8ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(up h 93 [89, 77, 125] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x153876)) (leaf 0x17e2e45b8a7)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1fa3746689d)) (.fork (leaf 0x340580a012223846010) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1ba334658c5)) (.fork (leaf 0x1de1bc3382f) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x15e2a4538a3) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x1ca1b432845) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1d632c5586b)) (.fork (leaf 0x1ba2844e81d) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1ae35469853)) (.fork (leaf 0x1021f43685d) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1de2c4578a7) (leaf 0x159eac556)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1f62f45d8b3)) (.fork (leaf 0x1021842f85d) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1d239c63867)) (.fork (leaf 0x1422644b889) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x19e32c4784f)) (.fork (leaf 0xea1cc2a835) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1762bc558a3) (leaf 0x14be9051e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1aa33462845)) (.fork (leaf 0x1d61ac2582b) (leaf 0x121892))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1de3ac6786f)) (.fork (leaf 0x1c22844f89d) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1ee3646b857)) (.fork (leaf 0x13a2444688b) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0xde19c17827)) (.fork (leaf 0x1e22c456891) (leaf 0x14d86a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 93 [94, 89, 125] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 119 [117, 103, 55] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x188f0a2ac)) (leaf 0x1822e45b8b5)) (.fork (leaf 0xfa1742a84d) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x16a2744c895) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1e61cc31833) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x10114b) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1722a452889) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x19631461883)) (.fork (leaf 0xe21a433865) (leaf 0x11f80e))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1be2844f88f) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x18628c41803) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xbe15c0f817)) (.fork (leaf 0x1822c4578ad) (leaf 0x160eba572)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xe619c31843) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1f23a4728a9)) (.fork (leaf 0x17627c4d893) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1a233c66851)) (.fork (leaf 0xfe1dc39837) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1622b45282d) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1d232463889)) (.fork (leaf 0xfa1b42682d) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ea3cc59873)) (.fork (leaf 0x16629c51883) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1b235c4c859)) (.fork (leaf 0x19e2bc4888f) (leaf 0x107607262))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xbe16c2784b)) (.fork (leaf 0x1e62dc59893) (leaf 0x1706d929e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 61 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x152874)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xbe16c2581b) (leaf 0x1d239434865))) (.fork (.fork (leaf 0xea0f41a825) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1a224446889) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1d6334658c3)) (.fork (leaf 0xde1ac2782f) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xb212422809) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0x103115) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xea1b432845) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1de3ac5586b)) (.fork (leaf 0x17a2844e88d) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1a233448851)) (.fork (leaf 0x1021e42c839) (leaf 0x12c828))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x610a212422843084)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x157ea8290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x2bf)) (leaf 0x1f22e45b839)) (.fork (leaf 0xbe16c2781f) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x19e32c6384f)) (.fork (leaf 0xfa1d439855) (leaf 0x128820))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1d62b4558a3) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1aa334648c5)) (.fork (leaf 0x1d61bc3582b) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1de3ac7386f)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1b235c69857)) (.fork (leaf 0x15626c45883) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xda19416825)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1656c3298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(pinD h 57 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 45 [47, 37, 13] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 58] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 1 (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(start h 7 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x185703604)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xba16c2681d) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x2023846c8d1)) (.fork (leaf 0x1aa2644a893) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1e61d439863) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1622a453889) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x2023045c8b1)) (.fork (leaf 0x1ce1bc33827) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1da3ac728ad)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ba35469855)) (.fork (leaf 0x14622c41803) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xde13c1780f)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x15eeb6294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1f62ec4d83b)) (.fork (leaf 0xe619431823) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1e23a4738c9)) (.fork (leaf 0x17627c4e89b) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1a233c668c9)) (.fork (leaf 0xf21dc33857) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x2023fc7d8df)) (.fork (leaf 0x15a2ac5288d) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1ce33c63847)) (.fork (leaf 0xe21b42682d) (leaf 0xd259d338))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x1f63d4798d3)) (.fork (leaf 0x14e29451883) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1b235c6a859)) (.fork (leaf 0x13e2444788b) (leaf 0x105e04262))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xea1942a845)) (.fork (leaf 0x1762dc598a3) (leaf 0x14f86e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(prev h 60 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x154878)) (leaf 0x17e2dc598a7)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x16625c49883) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1ba3446688d)) (.fork (leaf 0x108a0f) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1ce1a433863) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x17a2744681d) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1e635c698c3)) (.fork (leaf 0x1021fc3783f) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x18620c21803)) (.fork (leaf 0x15e2ac4782f) (leaf 0x14a864)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x17e2ec5983b)) (.fork (leaf 0xd619c32863) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0x104139) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1722644a889) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1de33c4784f)) (.fork (leaf 0xf21d42a835) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1d62bc5588b) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1ce324638c3)) (.fork (leaf 0xe21b43582d) (leaf 0xced96242))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1de39c5786f)) (.fork (leaf 0x1822844f891) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1be35c63857)) (.fork (leaf 0x19a2b44688b) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1622b41882d)) (.fork (leaf 0x16e2d4598a3) (leaf 0x168eca592)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x18c7112ae)) (leaf 0x1722dc5a839)) (.fork (leaf 0x10615d) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1ea39462865)) (.fork (leaf 0x1aa2744a815) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1a233c6388f)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1d22e454889) (leaf 0x147e88288))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1a632c61883)) (.fork (leaf 0x1d21a433865) (leaf 0xc758723e))) (.fork (.fork (leaf 0x10813f) (leaf 0x1e23bc758e7)) (.fork (leaf 0x17e27c4d88f) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1aa3144a855)) (.fork (leaf 0x15226444809) (leaf 0x12f82e))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xba16c0e81b)) (.fork (leaf 0x1822c4578a9) (leaf 0x161ebc576)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1822f45a89d)) (.fork (leaf 0x1ca1b432863) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1f63b4758cb)) (.fork (leaf 0x1ba2844e89b) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1c234467891)) (.fork (leaf 0xfe1dc33857) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xae15429813) (leaf 0x7)) (.fork (leaf 0x1da2f45682d) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1b234464889)) (.fork (leaf 0xe21bc3582f) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x16a2a4528a3) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1f23646a8c9)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x10960b264))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xea1cc2a853)) (.fork (leaf 0x1722d459835) (leaf 0x1736df2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(inc h 62 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(bitC h 45 0 2 (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 90 [89, 92, 26] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1776e72a2)) (leaf 0x17a2d452835)) (.fork (leaf 0xbe1742d81b) (leaf 0xde1ac33863))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1c23746a89d)) (.fork (leaf 0x14224446889) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x19e3346588b)) (.fork (leaf 0xfe1bc3584f) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1e634c59873)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x3783f0600bd1742d05603c)) (.fork (leaf 0x1ca1b434865) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1ba2744d81d) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1c234466891)) (.fork (leaf 0x1021e43b859) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xe615429813) (leaf 0x79072)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x156ea6290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x2bb)) (leaf 0x1f22e45b899)) (.fork (leaf 0xbe16c2b81f) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x16e27c4b893) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1a233c4784f)) (.fork (leaf 0xf21d439835) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x15e2b45582b) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ca334628c3)) (.fork (leaf 0x1d61bc35863) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1de3ac738cf)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x15623c45883) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x14227c1081f)) (.fork (leaf 0x1622bc48831) (leaf 0x164ec2298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 56 7 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩,⟨(up h 45 [46, 47, 13] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(low h 94 [93, 96, 90, 86, 126, 30] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(start h 5 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x184f022aa)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xba16c2a81d) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x2023846f8d1)) (.fork (leaf 0x13a2644a893) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ce2dc53827) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x2023045e8b9)) (.fork (leaf 0x1ce1dc37867) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1b235469855)) (.fork (leaf 0x20220438861) (leaf 0x12e82c))) (.fork (.fork (leaf 0xba15422815) (leaf 0x13a2340e80d)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x15e6b5294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1762ac4d83b)) (.fork (leaf 0xd619431823) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1d239c728a9)) (.fork (leaf 0x13e2744d893) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xf21dc39857) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1622b45588d) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1ce35c638c3)) (.fork (leaf 0xda1ac2682d) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x1c22844e891) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1f23646b8d5)) (.fork (leaf 0x19a2744680d) (leaf 0x1318b2))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x20230440841)) (.fork (leaf 0x1e62d4598a3) (leaf 0x16c6d129c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(inc h 60 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x17def42a6)) (leaf 0x1722dc53897)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1c237c6b89f)) (.fork (leaf 0x16625449883) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1ba344668c5)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1ca19422825) (leaf 0x11d88a))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1ba2f44e895) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1e635469893)) (.fork (leaf 0x1021fc3b86f) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x12620c09803)) (.fork (leaf 0x15e2ac5388f) (leaf 0x15aeae292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x17a2ec5583b)) (.fork (leaf 0x1021842e859) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1b22644b889) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x19e31c4784f)) (.fork (leaf 0xf21d432855) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1762bc5588b) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x19e324638c3)) (.fork (leaf 0xe21b435865) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1de39c678af)) (.fork (leaf 0x1822844f899) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1be35c69857)) (.fork (leaf 0x19a2744688b) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1e22c456831) (leaf 0x1686c9590)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 58 6 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1578fe)) (leaf 0x1722dc5a899)) (.fork (leaf 0x1ba1742a81d) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1d239462865)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1a233c6584f)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12781e))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1722c454889) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x19631c61883)) (.fork (leaf 0xd219c32849) (leaf 0xc658523e))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x17e27c4d897) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1b235462895)) (.fork (leaf 0x15224444809) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xee15c1b817)) (.fork (leaf 0x1e22c4578ad) (leaf 0x1616bb574)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x17a2ec5683d)) (.fork (leaf 0xe61ac31843) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1d239464869)) (.fork (leaf 0x17627c4d81b) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1e2344678c9)) (.fork (leaf 0xee1cc33837) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xae15429843) (leaf 0x5)) (.fork (leaf 0x17a2c45682d) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1b232462889)) (.fork (leaf 0xe21bc35867) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1f63dc798b3)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xea0e41a833) (leaf 0x1c23646a899)) (.fork (leaf 0x19e27c4788b) (leaf 0x1328b4))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xb215c2a853)) (.fork (leaf 0x1e62ec598a3) (leaf 0x1508f0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 58] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x17a6ed2a4)) (leaf 0x1722dc59897)) (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1ba3546685d)) (.fork (leaf 0x1a228448889) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1d633c658c3)) (.fork (leaf 0xfe1bc3382f) (leaf 0x12589a))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1ca1d436865) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1ba2f45089d) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x102a03) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x640a813024043084)) (.fork (leaf 0x1622bc5582f) (leaf 0x1596ab292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x1822e45a899)) (.fork (leaf 0xfe17c2b84f) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x16e27c4b817) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1de33c6588f)) (.fork (leaf 0xea1cc32855) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1d62ec568ab) (leaf 0x14b68f28a))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1ca354648c5)) (.fork (leaf 0x1d61ac3184b) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1fe3bc758af)) (.fork (leaf 0x14227c4e891) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1962ac45883) (leaf 0x130830))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0xea1941a825)) (.fork (leaf 0x1822c456891) (leaf 0x165ec4298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 57 6 (by decide))⟩,(up h 91 [92, 89, 75] (by decide))⟩,⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 87 [88, 85, 23] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1568fc)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xfa1742d81d) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1aa2744a893) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1e61dc39863) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1d22a453889) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1ce19c23827) (leaf 0xc4581300))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1da3ac668ad)) (.fork (leaf 0x14227c4b88f) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1aa34c62855)) (.fork (leaf 0x14624c41803) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x13a2540e815)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x14b866)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1822f45d89d)) (.fork (leaf 0xd619c31843) (leaf 0x11a804))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1762744d893) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1e2344678cd)) (.fork (leaf 0xfe1dc39867) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x2023fc7b8df)) (.fork (leaf 0x17a2c4568a5) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1a232463889)) (.fork (leaf 0xfa1b43282d) (leaf 0x123816))) (.fork (.fork (leaf 0x105145) (leaf 0x1f63d479873)) (.fork (leaf 0x16629451883) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1b235c64859)) (.fork (leaf 0x15e27c4888f) (leaf 0x106605262))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xee19c2b847)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x16f6d729e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(pinD h 61 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1816fb2a8)) (leaf 0x1ee2dc59897)) (.fork (leaf 0xc21742d84d) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x16626c49883) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ba3346284d)) (.fork (leaf 0x1021c43786d) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x16e2bc538a3) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x1ce1dc33863) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1e635c69853)) (.fork (leaf 0x2022043f87d) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x1322240c809)) (.fork (leaf 0x15e29c4782f) (leaf 0x15d6b3294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xce19431843) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1722844c889) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xfa1d42a835) (leaf 0x129822))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1d62ec558a3) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ce33c648c7)) (.fork (leaf 0xda1ac3284d) (leaf 0x122814))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1de33c5786f)) (.fork (leaf 0x1822844e899) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1ae31c4b857)) (.fork (leaf 0x19a2744888d) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1696cb594)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 59 6 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x2b3)) (leaf 0x1822e45b899)) (.fork (leaf 0xc217c2d84f) (leaf 0x1f63ac5d8ab))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1ae2644b893) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1de37c688cf)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x15e2b4558a3) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x19a324628c3)) (.fork (leaf 0xf21a433849) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1e23bc758af)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1922a444809) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xee1642b853) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1622bc54831) (leaf 0x1626bd578)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x17a2d45689d)) (.fork (leaf 0x1ca19431845) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1f63b47586b)) (.fork (leaf 0x17a2744d88d) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1a233c48851)) (.fork (leaf 0xee19c2b837) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x5602c)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1d236464889)) (.fork (leaf 0xe21bc2782f) (leaf 0x124818))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1ee3cc59873)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1f23646a899)) (.fork (leaf 0x12223c46889) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xee1cc2b853)) (.fork (leaf 0x16a2cc52895) (leaf 0x151872)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(start h 1 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 78 [77, 70, 94] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (ReplayFast.packedGroup 6 0x298c5308a6501aa1b7c3708b9284373f045348fc2842f27f450180d484271e8c5c042118c5e1a82107c9f313de0352106c90b1251082e6ea8dea8413387c1258e20840f19044154205983a1b22101c9c7170506be4748ad7035d075e22e81d68403295c6298a5a83ff1c0437b40e59fea03947fb41fd9e6e0fbc79c41fb86f214ea0fcc745153107de7848f1e81c73dfc0718f8083cf405c0f341f588da14d20f7cbfb0a7907b6231853683d302640408a58810b021481041e7810a407a0ecca6314c22e4a0ebc54f0a7d074629f8be10a69073e3628c1b0d8d073641a882e813302645bf408181022dfa0e5c6670c49026604c80950efd071e38380d4838b154c0e1c1d90a7506fe2a9853a81cf24a462b8926810b406c073901c81030204042877e837b1afc61586c083771e8c61b87a4836f25b44b78b92836b1a84615869e83672dfc3c08c370efd06be4af8c5712b906b65bf88750e9e2dfc2f18aaf0f01068618b83110185067e5c087210f45066e06d86ff0e961bda0ccc3ed07d2034a0cbc96118a625920c9c97112d603520c8c5770a69061e4f28186831b0e541cb80c2830f27a406a41858af214d20c1c8cf14ca29020c0c98d1322031a0bac53502e70e4c1c880c282e30e1c1c280c282df40f4826411d823a3a020b6c11d1cfd05ae08e8e7c82d3047473d4167823a39e2078c0f11b2d05960788d9482c703c46c9416181e236420aec0f11b1d03f607e8d8882b703f46c3415781fa36120aac0fd1b05053e07e8d80820b04146b54147820a35a20a0c1051acd04fe0828d64827b04146b1413b8016356a09cc10d1a1104de0868d06826b04346824133821a340a098c0f919cd04060808cd6825f040466a410382063322088c103198d03d665c811101ea32aa096c111194d02265bb8088824f23a452a4125871a030a091c6db0dba2e4a090c8cd14ca290a08fce9311d63a5208ece75000239da08dcac714b9046666f8ce1010f18ec0438b82820b357c06d8d6081fb35f43938d7e81f735b45e68d6e81ef36646cd80f382aa05845bf8747170103c66c580e11b1903ae6a68d4b178a348a06fc0df1a6d002e0058d471a6e03bc005810b021a351c0758cf91a12346c005810d01f2351c0758d491a5e34c46918d171a0e046467b40ef9786343a075cd3719de2ed4678400b823603c40868d0b021633f40828ced0202337407e80ef01e603dc07d80eb0016412c8248c6c8017002c63d40eb81d6322207dc0fb192503de07b8ca081e703cc65840ef81de330207ec0fd199d03c6086810b01f204040818d1f1a42343c6848cf919f633c46748cd71992047407a80f1195232ac6528c9900aa325a08eccb90d6a32d208dc10d021603e46998d351a46044c68d8d0919f604666738cdf175e3382089cd23177a343a088c111192a035c64b411181e23262086ccff01ba3402085c0f9020a33aa07cc10b021a03e407a80f1197632f465a8ca91956329464c8053192d04360818cca8217040466c4105820a040c07e8ccc820b040466d41039986000c662410199a2036466940fd81de03e465f40ef81e603bc65740f381ee03cc64f40f781f603dc64840fb81f603f4824904718d503f60058c7881f703ac64340f981de03d465640ef81e603bc64e40f381ee03cc64740f781ee03e4823904518d103e60058c7681ef03ac64240f581de03c464d40ef81e603bc64640f381e603d4822904318cd03d60058c7481e703ac64140f181de322c07880f3208240fc63140f3801631c2078c0eb18fd03be07780f12086410463240f1801631ca077cc8101d72dec63e400b96ee31ba004c0091826002a074c0091822002a073c009181e002a072c009181a002a071c0091802002a003c00917ce002a002c0051746001a070c0051742001a06ec005173e001a001c005173a001a000c0011736000a06dc0011732000a06cc001172e000a06bc001172a000a06acb7d16f22e3a069cb7b16ee2e32063cb7916fa2e2a061cb7716f62e2205fcb71001502f65b7800a81772db400540b996d6002a058cb4f001502be513800a815b289400540ab91f6001a054c8f9000d029e4798006814b22ec00140a39172000a050c8b70005027e45a8002813b22cc001409b8e76001a04cc739000d025e39b8006812b1cd400340938e66001a048c731000d023e3978006811b1cb400340858e56001a040c729000d01fe37a800280f71bc400140798cb2001a03bc655000d01d6329800680e7188c00140718c3e000a037c617000501b6308800680d7183c00340698c1a001a033c60b000d0196304800680c7181c00340618c0a001a02fc603000d0176300800680b7172400140578b8e000a02ac5c30005014e2e0800280a3001c2df8004809f001c2de8004809b001c2dd80048093001c2dc8004808f001c2db80048087001c2da80048083000c2d98000807b000c2d780008077000c2d680008073000c2d58000806f000c2d48000806b166c00440338a420022018c2c3001100be1608008805b04f4002402b81ea0002014c0f30001009e0568004804b029c002402381460012010c0690009007e0028023000d0076002801f000d006e002801d000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x3ccc7a4431b9e123c8218bcee11ded0c467718ef6861f3b8c77c430d82c63b3208ece4502390c2e723811c8613387471843079c3638c2181ce1d1c650bfe6f98e0685f737d4704400b8016378a17cc00b1bc1059669d813c81eb059407a8d1482cb34446944139a04a04e20add0230271051e8119028816f02dc6e5412d816e3722005c0b700163732080c12d1b6102de17c814702ca056c05b81011af10be60968db485ef04b46d94139a04e04e2042d019010909ce804827285eb401c13942aba00a0aaa148d003055503967ef80e484fb3f7407242459fb6091213bcfd9048905b67ea816c82d73dbc0b541699eda05a2071cf6b01c609dc7bc40e381c63e1a0b1ce9102c50586747816082af3a340ab42799d12055208fc00704f209f4743811f1d2d09f613e8ea484f309e4759411d9cae047209fce55027d04ce729813282cf393c097400785e6059c0038e4d05223972003c0071cd50bce71b82f19c460bbe706827f9bf209d66f482719ba605766df814f81ee36aa09ecd51023103de13580f702ba053c6b88d4f027903de07b8d9c84d734e4127cd111a490446652811082df328c088413982de04e41389032827304e481d416f82de093c1389030849f04e481c40e581ca3fcc13a8fe881cb03947fe4245848a3fc413a8fe6848b03947fd416d82da3fbc13a8fe482db03947fc416b82d609dc7be416b81c63e2a0b4c16904ee3dea0b4c0e31f11058e0b18169023e3a7a0b4c27d1d59058e13c8eba82c305840b1811f1d39058e13e8eaa82c309e475c415782ae058408f8e9a82c309f4754415784f23ada0aac15502ae047c74c415784fa3a9a0aac2791d69047608e8155052239920aac0071ce504fe0b6813f0522398a09fc0071ce104ce0b5813305223982099c0071cdd04be0b4812f0522397a097c0071cd904b60968163016e35d40ab412d81ee368208cc11902c2055409f8d72823303dc6cf4111826609ac08c812f022204b413f4231826208b406385f7049d05d65c3857502e908be40a881314a9088e122810f046208ba10ec0d7049d07fe06d81fe82b329845318223043903fe06d8159025203fa108c66f0421072e06c81ca82370c04181811a856f228415b42ed9a9a1b546a5417b8d46308c354417996fe05e45e4817a85d714f45c342e78a6a2e1a171c53f170d0b863d58b8085b71e245bf42d987662e0a16bc00111790b56002890081d303a42ca42d388322e1206ec0dd0cc90b464e08b82859f000416b42cd8006184a165c0db01fd0b261da8b82858f0edc5c142c587762e0a161c3b917050b06070873c833b06745c0417f82fe2dfa15dc17916fd0ae60bd8b7e82fb05f45bf42b581b61bda159c77f16fd0ac63c38b7e85531e045bf420f81d22da2004c00916e5050629b8b86826b0364312410380121672077cab9046e28fa05bc141016e35546a586d51a9902de15481351a6e03bc09a8d37055202dc0818d291a2204cc1358119025e044413f812d19462e9c65240ef9a46349c0778102816f02dc68741779e6e083c79c40c982ee2dfa062c0c9018a030a044c08701110ab66e787b91ba109fe13f8cb6826b04d469f427384e64042155c273201d0aa609a8d4082330464671426b84d633ca152c7a517010a867f58acb1fd90a7e772836b1dcd0a7670f883b1c410a5e79b89eb1e710a4e3e381c901aa001406942919cb6228472c428d9c5a387c5f28e2085173b944b98ee685132e145dd8418850b06342a0425f8326097c06a419183222e1a0e8cb85083a10fc20c413b82a60a1c13d41378a16052426a41318e961d44063411783e607c406141138c9a1afa086c1d1170d042e5c0872504250416031806b124d03f63af8761018d03ee06b85d081f31d6c3aa80c681e3045c3868b7e81bf24145548930801703ec14280f101fa04046bd8105026e04c400580f9021604346ad8d4b1aba044c06f8d0f1a9a19e467040df99ce33ec06f8d0f1a9a1ab467840df9a1233dc6838d1d1a5e037c6a141318262345c09d80eb1a5504de09d80eb026e34bc6a2800b1ab90a1607b8da481f736e46db82851b4e03ec6d44285820235dc0ad8165028f03dc6d14101828e0a1409a8d45020204dc69842859ab204d469f8d371aae35345e38d4a826b04046968d2b0226040e07a8d12820303d40988d1881eb04d414282890202040c13f80f485130464672428584d633d213fccb30bfa32d2003ce67000e39a213ecea1000a3a8a13cceaf12123ac213bcf7114463dca13acfe115623f8a139d00d046e402a138d02d01d240ba09cd035001240da09bc1311a3a04e4135810b19f104c609b8271023204c2138c26b19ed09b63928893105909ae677864f19e109a66a58d4d0dd21b8c06a42679dbe3bcc77a8ee51dce3b645fa8ed084c7035406e80d284bf232c498425d906e20d40c9425780020c6416f82d684a72aac54c424f8cd217542e8424d846a092e3338669018d09264828aa91531067e0cf80c6848f290c6278a44848726f45c1412587120492120ca97187a2a7211fc53b170d08f65bf815309ce05e211dc78316fd08e61cc8b84846f15545c342358d8601d4119c6cf01a908c65d8821e845f09140878220845b243c48880c6845711e423b80c2844f136c2728b9080eb1b0c03a86be844b26fc5c142238dca1b9c5c9421d94ce) (ReplayFast.packedGroup 6 0x9dc21883b288a3154c2a0428d9c5e0a347058e12889b0d5c52d444b8bf21d0c2ea80fa888b081c19180d4888310c47d3443f97d20b1a21dca0306ae10e600183f901a510de47382d6881f0a2c77743e7970e07ac0c241c99b9e37440e081c901a508ce3668232876b1b0c61286c683db2e1c2a781ec875b19b4352403f96fe045401f8151019103be46380ee85a3038406a42039706080c16842a18542103c7c68ef51e0e3bbc1f3432f8542103c7c683b485ef0a841d6416f881e0cba0b6c2a102d9038e20780e282cf05bc17b4111878e059a003c16f078e04440038eda82af0f1c0ab427382de04441398e3e82c30f1c0b0430d878e0c32080c16f020103de088816f01ed02de0b780b6852705bc088829284e305bc0888270825f04440b7812e886b04440b782731c7105760b7811102b9053e0b78111029d04f60b78111027903ae0b7811101d509ae0b7811104d6385217fc00b05fd0bee00582fa84fb0a8413e40e58542039217ac2a105e90916150824484ef0a8413b43339f1a0cca198cf8d066105a6207816882d7103c7af816a88673e347ca44319f1a3e5a217c66f0ce2031a095c12b05950086064802102f910b6334875b06e10dbe5508aa717250b6e06a835711be2962050c7eb0fda2e0444987250142031c1b7805b021508ee5bf82db185a08ea131cee504c63b9a215c5fb15ae2572213ce1f04aa3882210c319063e030a0e1cb870af2070a20ecd4d0daa352a20dc66d1a1d04665c18f0f03fa046220cc2a704f5105e43f82a8882b04440b7814f041605741568dbc88270a7c76c8ebd1d8904e6042829103ce04e2206c8271882209217cc905153104b65548a9c801705bc17c812d1b761044206800a825b04b4005441187ae369a0b7cd6d01e235ba088c1110bce05ba207cf63142a3d8209cd02b0271103608080b688170ab46d441d7970e15d40eb40a7814e296a1dbc30508860f8a0cdc3b71701015606387230335014e02a80530d7d0176362805d0d7d102636785df072e101e61086a2880b1b3432086c88407308c101440381aa17c411a44018d9a190436243fd8886288c0c983c306c90fee28284d48397191c0e541b590fe178c0da43f591d2297a0d9cb7f15721c2c0d941b790f622040db43f38c9a06f20ddc1bb1701029e0538a5487df1b6436b8b9287d72e14193844305110ee60c983b901a90f9e78283b59e3a3cbc1da43e583260354466893087c31ec406a43df91820b5a1eec64701f109767da8fc68373373c0dc8dd0840f387c4228e2082333c5c7958f4081eb064c12e820681d703d40758118867b0c7c18c81da86770cec19e80c887b7373c3e68dd087af373c0d58dd087ab3cdc1ff8f3887a701a411d43c5878a2e021e7c14702b5017e5c0810b0e4a017a1e6cdf71bfd025e5c08719105a025c17043a180ee0352194c97107410c8e70f88491c41085e79b82171e710236415808d1049077619483230185076e0ed81dd01850f262f88960878f3a0c46a8e84878b1c94564810b00bf017c17043c3944617c40cb43b5865a0d0c1978f59066205a41da43c18e12299c51e437b906a0dea06fc8d101bd0efe7978f44877b3d147ac43bb8326035446e89668773233449642b18552019415843b79592042a1dac3391f2e0eb41d9cfa707633ee47e543af91d22b1c4b343ad84fa09dc0428291028e079c0ad43a991c6231c16b43a7906e03521d2c83701b90e8e6ff8e1287431784557892b189624b20d7c5fb035d0e7e0c980d5119a037a1ceca3f012a291a1cdcaa911a2019e494806712610e5e2ef86cf0d4d0e56554836287271b3432186c487232e1c0ef838d8aa605021c4c4e1026d0e1e5c188d1165e08921c2c5e3157224a21c1ca0d0bc618e443f86a087031c943268b4910490df636686330d490d8e1ab8362856729141ab806300d20aca1bdc71d105902c60588b9286ef2e1c2bc810c838b2e1c2bc81c486e72e0456b810a86e3175c07d436f8eae1d4c063436d80ea1b0c035835686d71d343a480c68253041c09482ca86d3041c0a182ca83ff1d240ff43678c6a1b3435241cd8e3a07321b2c0d50326237c4b34363948e2914466835f8e120352054ca45015228fa1aec641106e0d6e4178c3510550d5e5328a6701a90d565bf81a7008a05e2180c301059d075e0eb8b86805300ac01482e6838b07145c3435388ea11cc06141a38346069c069434d923e249451f434b91c60b5a050c0a114a90d260518a5486873d147a381fd1e563c3478b42f39e263c9a178ceeb1e010bbe7608ed484f33b0476d416782ce09e215fce251c710af67128e3e852709ac707427f9bf6383a13acdfb1c2905760ae8dea81ef03dc6e341559b5a371a097c0f71b81047e6d68dc0800f047c0978155000e3a2a08fc11f1d8504be13a812f05e6394213ac27305e238ea139c27105de389a138c26b04fe3842135c26b04ea37f2135c15d04e237b20aec14f02ba375a0a7c0f7029e370a07bc13d01ee36ba131c37312f225fc1b7826284b71efc0e08292849f0afc15e41658b22096a07ac0f502c9046607a8d3b023209ac6a9413d81ea04f41278d3c81cb039413942f581ca0bd213ec27d05e90d067df8fd0867f3efc7e743399f7a3f3a199cf991f590cc67cc8faa865f3d740b5432d9e6a3d2a195cf331e950c9679a8f488643))) (q (ReplayFast.packedGroup 6 0x10021fdc0490fd601cc0f0866d08f600041a48727093e0da4062425183c20b9c2ba8b8680df2e1c1c5806e844b387c1288e2080df089403783fb0ad22e0426381e1158e0b9c24c8b4b0952239407c4569970e0784263838b0ad111862fc846487f7131c0f082250c6a01bc5c3866d098213242658ac707f60e2c17384610276032c0c7836916960f0c2b582cf009217c4475849f096111860f082e70fd62d2c116856b08c200ec2b6446188c211922b6c5ed08f703f423d80c68ad70d5c52e820111be1c7406a4569970e15d41734225941a131c0f0838d11a208922b2c38b0219158e5a481268ac31c74100438d970e0dfc1c6455f88ce1a9c2f380c88ab3036c39085590785157627d8509087914ee29d80c6839b191c0e6455b92c630744b3428385060a8c13d455994aa23ac167452d8fba072a293c97901a914460fe8f0c823723ac52c8c35023512be2638529170d0a4614881e688df12bc063441b8a120a5421e44158a4e14421a0c52d06810a86293841b08dd01fe03f852d05410f1e293841b08290cbe296832e85ef14b417b42f180fe0bc2003c52708360f1c00342738836149c139431b80fe0c6a0fbc07f03ed03de20d80f68527106c293829284e3106c2938270825f106c09744358836149c21a415d8836149c0ae414f8836053a075c41b01d5082e293820a84d7149c20d826a85ff149c17f400b8a4e002c6f98e08810b14b404241e78a5a079a2abc07f1e0915562938df08a97149c6f7454980fe3c1a21ecb8509422e4421e82d288c32394230404b80961df40644295852a06940be4387941a0e1a2a1c895046614fe10286c48a7b28742f883ba8a771c8c52a4539943a17dc4ae42e3970e150c2b382e28a6f2d244748a5c895f17d4257409b8e36026c27545358e36299c27543a7906a0e9a299c66b143a0e4c20141398a5a0bd409c45318412382a297ce2b1bee09fa15ec2bd0265113e227810288bf117c768452da0262d2c80a42fb8a4e37c417d428d9c320a3212ac6a5182e1aa2035c10500d63164497425184aa0944069452b8aea2d2c254452983be0c220a5c75d02962e02293cde503c2379a292cb870a9e0dfc0a04523970e0e2c2bc84f683db2e1c1bf81ec89ef2e1c27b82e68a4311ac23483c28a3f0dd40e2451b88823ee20fccaaf03f1145e5328a468a270afc088404b8bca012c5bf451188360ab45bf841d08dd143e2a8821e8a0f28541694503883634dc20e814e827b106c09e44cd9c02384c26641fb8af207ea280c4851db913fe5c18a0d0c72090a27ec90b121a031a27ccaa9148d070e1c581c289ef301411f44ef88c60c2209ec41d027913b65648a9881ff0d4c07f42b58ebe0ad2275ca5918aa296a274c0f1022a28fa1c0c89d0701128620f84a085a30fe44fe82d089cb04cc7148e3c89c7077c19942598232038a0b2c1d304f5022e045816504b104ce1e3813282230f1c088413f878e04fa185c3c7061504761e3811c85a30b4406944e1958e2a721a0cfaf02c63ee41a082f707c7086c7e543d9913a1c94320840c80470f8c01183d880fb045414381db00fa086226fc041007a2e042fd84ae879b38b4146829d079913762a885750716077c2a044d791261194063871f105d134e6e787d51ba11346772897f1dcd13361048e2881d3153407444c5913a1c9441844c3800a035225fc29b097b228413d44bb892e30541b344b9966a20e441443c79c960a6c72440b7878e02dc1c78dc4816f02dc6ee438f9b9e37446de8bdd1b7501fe77e838f1df501c6038807f018d05c65c38171071912de5208c4d148912d63398675018d06a60d481a5172104d6317813489372e141ba8443093512ce6d4815516fe37646ed83d71b76047a24dcb850626126a258cb4b0aea2952257cb8101f2084a24ccb810bf61262256c641120a0ff2179cf411e860a5c79182f289572b241f087450f5d127e40e849e89531c945648a54893f1c7440d849e894b223c36886c8871f0e3c5c2421d80760872225c22d089512862148b90893f08cc364449b88460b4a24ccb81113a042a24bc6350d9a1a9a24aca1d07e5088610f8bb104410876098821c8863387c1288e20858b2e0c1618bb105890cce5df827a86132e1c2a8845a86070c241818e1f1c42385c5f28e0a817b08ac17340798d4601e435040b1817a02c2198cd37083603aa0b5c16b0665055e0b58330826704cc0ab43c7816e377a199c4310665058e2188fa882c305841e381631d9d124e0b08eca890b058476441699eb605a21e1c0cd09090a6e14d888516fd0ea622183c28287242c1d44129828604a2216c90d085901560208054892308dc11f415582ce05520acc1d902b221ec352448f91a22aa4494448d970a032a245cb8704560502244c5df125d121e7ac8168890b033c06144838e060ad2216c5f5085912064c688e708c1083e596820e88ff0154063447d88d211ac061447b8ba603ea02ac03d00721f6c02a447191a20e120b7c16f066111be0a7815d04160f5c6dd44339e82038e2198f5501c5119e3528c150d4d0f863da83e088cb1fb43f580c6877b0ef40b4446191920b5a22fcee517ea3b9a22dcb8702822ffc175445996fe05fc5d4817c824f2b1c0934151829a054406144578e162aac51f44558432009410f44539c160a747098e28882f2dfc2f184168767) (q (ReplayFast.packedGroup 6 0x32a168c3ff05a108161b48233040903a621480e8894b045428744a19bb2152a180c42106010afe15f81108257041c095448184b6374223dceef0aad048e09183568897047c10541e583c607940614035806a03045c2403586a200d21e7ca99187e2a721a8c90508950b0638e8a670e1220d4160434f9562091a1a0cb7f07860bee08384968597082c70041bd82d6038c1a0418f841609fa050c0a1152901fe79b8f3907aa0b4201acb7f050e06f40a2803503a601fa01ac1bd006a2e1a03fc2a704f500d66d48101016e0bec2aa8d23027a12cc2a58e05060638d408e8e0b1c2e0f34720813f02c22e145bf81450196107469b82a11c02120471e813309260a2c18883d7050e3d347e981df04f606240c78195019e03346de82bf02223b1c1338edf0a920c6c01a8b85019a033c0ef838b16fe0a1c7a6844306b20b4c1558ebd04f201fc08a847d05960b3c1e1407f85163ebc7918fd31f36086c03f9000806b3b4476c8eef0aae00d2155c351069e0aea0f3c64108f505b61e7816d0556079a24fcec71db10b4650182d0833f2e0407c819e87630dd4169432f9dde155c78b424f91a213e20decb87158e24145bf81bd02962aa454c41bd970a077c4828b7f050e2b1c1f0827b114219b406780cd17021c9424c85fb054a17ec2028725023603e432386c9094a06f41ef86d30d9e28841d882db00a2024201acfaf1e4640041ef8f9b04360cba019c035158e093a018c035006600c4250449796fe0a1c0a28458890708940028444857f382c6918d370526107421a82bf053a37da01fc03f08f90ade7008480849f00cc0188519056e093c28e403f96fe0a1c01f4097812e2e02240ce0b08a6384c297432d9c7a04ca17ec20b1c02384a149cd231a6e107414941399e5e0cb41a1816f090e0ce42208fb91f9609dc09c42cf85fa0b3a14cc5670a8e08fa074c29901d10ec6553836f03b22cd452d42f7867211041d882f688c3177c495444b88962b1c61f812c88972b1c12443e1850e138a1efcb8708fa0c22179cf191e560bcc2888f4087a71c8c24140fb896a031c2fb80fa85df234455482ee87532cbc1ca438591a22aa45978a3e85e313f424080c685df1c2452442e185de0bc2158c8c5086d0a8e116853880bf017c33642898bba1b3c0bd423b91b60f7a034c2d708c1017e50680690536132c02f8b7f10ea2e1c0ef827b11422e140608c15098e2b1c24b845b06120e2c11b854d0a8e2aac128823b17021d1439283e105c108ee01a805f16fe132427d82a3087a23444828384830b00dc225406d87160612034cb8703be017c5bf8ac7095a28345c384c7170a0e2c17385751696017c5bf8aab08b6151c2a684c9158e01a45c2805f16fe127a034c56b0bba01a426484cb15261d3c1cd82810ab901a615883d304761c04317806900da08b40bd83a9051112b65c0874509310a06151828104f5127e06084ba88df234412143f98fda0fe21e9cb7f0bba0f4c355405f80be2e12201cc350805024606a83570122091a1c3cdbb070e2e02230c40306d1111e3aa871f090510e65c385750602045c17343f98c9604d21d0ca23088e0da21c3c12f08710d2e464834a84db18e41c3405f80be0e2c5c341db944228640ec41cb819e076a09dc3d501a601de79b83f91e7101be5548905153d017e03784c7098213242658ac7170e043425381cb170201dc0e58b81098e0434253806f158e1d641bb8b4b0e4a227402f809680ef0334067828703be04ec4508377169612a439288eb014e296c4168825059e299c03b80c301aa041c1e285ef0e8a0a943e3817c812f025c13680a70742209221cc20b08160a82004ca1f0011072e263810d094e2e1c33684c909962b1c2b38b4b05ae100c21c8b8703be131c0a081cb120a04342538b4b08c208dc56384af05ae19b453f82510466030442c825502f618d42ef856a88c32b1c5548a9e8873032c14381df04f6050414188a10a9a0da460e84050aba106e506819301bd100e024804f0ad50da620084028397032c56384c7021a129c285866d170e2d2c16b8a930992132c1b484c70cda043456384a716960b5c54984c9112a072c14484ad08f60ff20e5c66d00de2e1c263810d094e2d2c3a78a930396159c06680cf03be215c245854d046e2b1c25782d715062a4c27d84c10992132c128823304aa26a44d6863509d215ac20d839a86d30a1c0ef827b1142063c1b483c3059e23ac2ad81930c8211ea1fdcf371e720f5421c821685af011c026856a8397046c07e862f0395094646785168237232447282d6816b1efc3e380d480df0784263806f046e116a037cb8703c2131c037823900e6094405a83fb016a2e043ac84c7170e01bc11c825103c20b9c5a58c450952046c1b943fb9702131c5c3823905ce1324563813b11422d2c25487250ab2028c237411b91ca118205ac4c7170e01bc11c825103c20b9c039811b098e2e1c037823904a202d40f084c7170e08e41738073158e18d45a587eb0ad608b42f883fa816b131c5c3806f047209445068073170e08e43f5822d03c20b9c5a58ac7016a01cc3f5822d0be20fea05ac56b009e0134622866d158e08cc320847b016a0eb4428885315522a7a08dc0cb03c219b426384c9158e04ec0c7836916960f0c00082cf11d6046c258853b14ca17dc24f447b809e013411986c9183a) (ReplayFast.packedGroup 6 0x2e145c3802b095e12d2015cb7f00560f5c6d48b87016605542508e0b020202dc7028e17079a002c1818e35095a05845c28145006a04640ca82eb07c2030445081890a3a0454066866d00be0adc7e9832d09263b1c76f830f170a0e640f3854b00b60d841ac82d3142a01cc5bf8287028a0aaa039c0df128e24f44a1819306da024202dced11d8e099c18d8f4d00b63c8c7638ed905b6099c18d821b1f362e141cc8faf1e9a2dfc24b82f101e2043c21080e314ce091c53e900100e5016e02d900081c73c8c7a68b85074210ac1fd82d308f60c84211843502de3c34797833901c504665c28b87006a0e640ef8551019e033423e8140822b348c69b8293083a025a085c66d03cd025e289829d022101ce76382671db20c6c0398138806b017c01a40918e3a2962039c28b08f5016e7918ebd00b60c2c240832a80b73af418582e1086a04647978343037900ce5bf8287022900ae5c0827315b602440158759044a017c5c08893021601cc4328097152a207c40880a500b6135a015cb81044a09cc048805f00e62e1456d8249170e08e45bf828715b61d7407c83e105d6000405280a3013e00cc1e18453005605f422c817f1562179c50689288abb234449940918122017c1a8434984de033c05e409181222e0456d849881232e041398adb044a2dfc3ae8b870472017c04884df06922d2c175828703be00cc27b823f08b208dc078807081232e1c5c08b850eba09cc56d8b7f05d60a1c0ef84e31142033c066866d07be2aa45068b810e4a24142fd81e705b60e6c04882a486932274392834907ba2092170ced105160b8208ac11502f915661918557884e03fa2aacb85032211d41e14273970e2e1425a84ae844b08945c342639e2e09ca071cf2307f6098c7a2847b090e3c5c2208f2b1f723d04071454b943a01722a4c66d0536095229dc47908ee0f0a0d7ca1d035d14d614e82bc844b017c112436581962e120cbc19306ca17c40cb41699e8205a2299c379072114b61198254854f2acc5308a4682cb0a9c0b2452394a20a9227ac4931db913ce1ab8a5a800b382c6fb8dbb1b52348c09e811f000a2e0220ac63513d22722002c41504fe0012082c5df020a1a9a253c153177e0baa24ec23708b511760ef81be88a704345a5872514a9056e11b8140814f1c940534085810a056a201c72508b90b6e20182da837f0de40df426988a60cb2029c64d143a014c07d422583be00d45c280cf019a0d4c0c84207871a3024268412b894e127417340ed98120502002c513040e109c0958d4d1a9609a40768005044913ae075811e89bb3b74266cef307e506461c584cc831b06340c844d186fe06fa20cc14508310ad63f586fd0e2a0ad2266c57505cd12562fd889d092906566dd81950993051417544a59d7a0c2a240c4351e5d11765a488e914a904e621a8138888f37dc6ff827509910fe67988f44861709e4145847a822337dc13885130a6204420e0c66f07f1053608781c108b104ae6d48b7f0a26044419180ff8902373a03ec14d0255004e0f8801301fd003600a800d00f905861858160823b04740b0430d86160c320a3c11d0619021604281468637152418d44358a923c721f9c5491e3502de05b8554827f390c09f43c59bb6152a0eac4d1170d02f605e8b8682570754095429985322e1a1a5c98d0695061601c8184852b0a545bf404b89ea012a0fdc1fb170d0ef622e84dc843b00dc10e420f9102083a074c4f301d10bce3ed844684db18b4296406b84da2e0a031c06300d507fe3f5872303fd04661798118856f133415b403586a200d21c0c55102810bee44a8532822310d4088420f9422083a178c2fb16fd09ce79883bc8267281c1b740a184e604ca04bcb810eb2224c1e2809710ca0282038caa911a228fa01acb87006a2dfc038814507c20bac450866d158e287402e4165850e0592151c8e9054501763268b4908021b1402e835709d6297438e88e10465015e02b80c685d70a1c0ef827a8453190c06e4203850e2e1c0f58551094a2e1c0f580cd019e11f41758229028209ec0a6818c81372834556809a839f082c13a409b9102083a038c03516fe2b1c5c28b87170201c448283e102961492038cb87071610b4038857903d6148c11f8237155214d41288233013627544e6853b039e1c8433382f081372e1c0f588d1071615e411f82370a3e080a038c42d07022d2439285570952227432680a713b60fcc41385ef013603541c98071120a14920dec4870379155e5a488e7095114ee4e889d314a914e65a4864d113a1c94206416d853a38a2072c23304961a9a071c0e31f963e8c13b8fb501ca3f1c042816c898f2e0444e84c68a5f17bc3644135826a031a04bcb810eb2224c39280968a532d2c293cb87071613da292caa909d914766918da916fe34dc20e82a08a33299446f8a5c86bf0d7c1234511970e07ac27b42db80a2012402782da8a1f058c7dc44df81962e12268c47d0a490f4e3ed83d2882b348c6d484150415095e23e825688573b9477384d10a4d0ed6472842a866317c41da4033831200ca059c331027a02cc691440f881e155a265ced908f5132615b82091c51131e38f84de89832e1c22e84b38a522e1a01ac03509662e1425acb870aea1592259c49d006906566de81951b7512be23a8473078503165c280c4895b390409f43ff970a)))) (q (q (ReplayFast.packedGroup 6 0xe2c11f43cd8e4a0f32081c50d020510ee289801909a6120a11ecb7f050e08f2203c31d09a90fae51182d287cb077c0c6436b9496148a16fc4070d4d0b0e368887b05bd06361bc818c804f242420a4025804e0094161420d970236ec15682fa832b0c1425640d39552231c10640bf92160faa057cb8506d601fc13780af15922e1c1c5895501f902be1b580d700fe25345c1826f007e0dac24e8b81170a030403f8677155223441278251054e298c048885710b221e44378a9f152e02fc0ca8b93015e084200dc1990036034a1d7c23708b505fe0bf827e808b3cdc79c83d5027610ec001804484cf06a415541c98bc621d413381c909f90dae5c3836b08ee0d421b5cb8706d611e41a8436b87862e12188c8cd0a2d024650688d106ce02441ce80d482eb005c0088b8708e605d20f1c47503c50c3e187831108be3b721b4cad70931047e09e811e86c3193450e86ca86b324141dd434f832611841f24349919a2994238430b83561eba0b9c35912e2177c0b942fb9b8a1282178cb8706fe08fa16ece171c590b3e5c381df040d0aa6768828b0995075e5c3837903ad09965c3838b05ce1c945a58ac914b508c617880d480ff19dc118835100fe2e14065834916962254132407f970e0e2c5c2404596fe0f5403b807f0346011422c82bb01e20d3a132cac700d108c65c3826f03ea11d423983c3170907d60c88b84814336f45c08b7f1b5202820cbc02b170504e61ab8138831b15d4228417183ea2e1a07ecb8705ce1c941c040d78a662e1a049c35701aa233427c408d920a065a041c2dd01f9007e532801e80db01b45c3401f94ce0da2004c01f04de00245c2819080fb0aa45bf406186163c5a004c061001223845638138801300245c2406194ca00245c2403b80c2259a004c00901960bea004c07d056a0024137801f170a0642004c71d010601f4326889516921c7441388450126035c01d808d10aa21941b082cf003e00fc137867704ca00241b5817117062e140c680cb090105c65c381710aa6041c10f418d8e3a209c41e884306de038a041ca67059e2d2422e80c680fb0ebc00f826f170a033c0c6808317060d2c06d807d16fe004c11843af94ce23a45638b4914b9020e5c38577010506360c68b86821f28741d7401f970e12245c2401d803e00745bf810f0346125a244c0cf019a08ac1a842298c6a08a21b5cb7f155617541b5435595622aac1aa44818da6285c3624471948e30bc52144378e161e2a1e9c75f07a500265a1889b158a0022050c3d7014100fe5c280cf086e033423e8b86801b2dfc2788c05001a00fa20bcab90e16105a22ec8e714ad0aa62f182a884531b344f48228886f09bc184442b834600ca1d6c44305a50b7e31c83ac859f192444a8b490fda02320b9cc4d1255044e50e8112818711f4061817305be0b3a0fac57503e90c061c1887f0c7230ac18041b396fe178c0d943ed958e08b454c43c9958e14621e3cb4b0e4a1032112c971079102a63858aab01510656112819516fd0b265c1837505910d2e487834a81db2e1c076823e873328342f18ab90ab90e1e5c3846309650e065a5857514a90dae5bf836b05510c565c3846d09690a863168254842310ac49841bd8ace06f20bfc13d070d05b61e382a116fd02561c08b8680cf019c04a41258422028207ec12502fd03ee07e80fa82bb05740b642ef82ba0e62151cb2f05dd01060208436806f00dc15142c987da2e0a0cac31503290ac62688b86840f081c5c341ef88ba2e1a0dfc1bf170d06460c88b86838326341584083970e07bc173401393220702007c00f0025006e04182c88033006c00c81b08897007c00e81b080a7014c06343e98e8a094a172cb8305ca0fa416244038d4a0a6c2af406f958e01ba1c3c3870805111e55581c6869303341a4438988c60e2221bcb7f02622abc21b42cd92e20b3202bc07b00ad10fe11980d50c861b1a21bc6ff082d0e7e0c9890508c20e7a215cc1712590a8e56382a287db020c1f682c684472e1c1c5851083a7074c1438222882b2aa412044039b762e045bf8da7055a112a1f5c8c7086d0f3656b8a54873305b4196436d81e21c2c0be4361912a1032147c29b051e1a82164cb83087e0b22182cdff1c320f32135cad7080503ee11680fa8047110c182802282db04f40b38dc509423804135816d0141097e506841482470d5c09185f10d85025651f8a47012a097a1acc9710911084613885348393283410841b988da04b20d8cdcf1ba207245bf82ad170206e40d842bd920a2b1c105c8e9143a2572050c13d02ce3714250811f0416111c6fb8271014214c415e4301941a178c34f42f195560ada170c1f706410ade3838a67048d08965c28225170d099e5068470844b089423c847707850896193844307160fac1698677142a21d414484bb0716099c11282371556071e1ab8a4504a2071a073ca0d0bc6039a149c15f09a906c60d880d283c7078c094427392b2255409c42678aa2118c112c1df028106f62b88b90824729845318122832b139c09b4113912a044a0c4ce29027d05fe18080c28273297461a8a588233121426e40e394ce024c123402b80be2b1c071802a8203216442b8a9481c72aa448283ce8167219c4358a948123177c36786a280a722540294073846e08fa02dcc5d09fd00ae015805f049100d6779831a8057) (q (ReplayFast.packedGroup 6 0x2e045688021094e14ec18a826508a619b444e82db14ce23941b483dd040900b622f8b7e804306647058fd3170e2e0412d8f4d004200b41f04021804212d425740219da2348c0b38df7016e0834182825b1c6a12b45c08dff083a36ec69b812f058a13d408e833f088205fc44e85fb00420cd47cd8f231f5e086c22f8da901fe00947868ec703fa3b6417b840f08b506666918b811bee08346ff825b0196107471a8dbb1a6e04bc162889d0bf6147c7868b8703be01b47e98021066a3e6c7a684af01ff3c8c0b380b7041a047418284ad067e07dc286830702de3b446dd8b811f5e0cdc10d8199090e0bdc6d483031e6e3ce41ea8f2b140603fc1af43379f5e10d219acb85170e12cc23584690785096e5c0875906d1093669b841d02fd08860c48493027d06ee2858f1682a310fc3364025804a05420cccb8115ae1c940dd41519b7605445c040e791a22ae407340219702008444c85fb0eb20dca0cacb8506ea06520a8c1150aae144a012c3230a2500865c0802515a22e1c0ef8b830aa63c3c69181671bee02dc1068e35023a0c14256833f03ee2e141bf82f1040e2d2c1e481510bf60664211845f113a0f3416b84c716fe008447283eb049906665c381df170a081c10d8faf1e9a3f4c08c81af1e4607f42428f9b05ed0546568890507d22dfc1f0802d8eba125a012cb83170e077c5c2838d0a7500865c28319067a2e045c18375084617ec143889d0cda03341e1840502a2041c1108459005a008419a802504b61c941524021970600840cc80c8858b117423d84ef081605b20ccc199066e0b12195c21b065512863668254890b033406781d488f7082422e445f97021c9456b85fb113a06ea22ece0b1c2613942ac8498841b059c1064225943a0892209c51b1fa6104a227c515089d0fbe3a285248247298c53083ef0245113e157844e85f70bec09e43ef8c820fba07bc17101ee09de7e982768653223c44f8b92848b091407b4291920a0ca207bc29101ed10d628d821b08690a4e27d8292876713d4762845f1db205bc23d833906860eca22dc28b09091106145803487e709f421983f2886b0ce420943f38a1e0fca17dc41105f503de041808481d703ac20880f685ef0c841df816f05ed104e13e83f39f960fcc04243b384fa121c1d9808487e709dc04143b38766020a19fced105160c5a0b1c163067d0f4e0b18fba8657110419f43079e5e0caa181cf2f1e8d002e005830685eb002c181427da00209f2148d00105e9020e8008290801f003c5c34017802e020a1ddc0cb17090ebe075841282db05540b6437b87e614320aac13d02a90be656382f886c3225433582a081ef03dc250435f86be3c5a173c1f706490aa675e82a8844b08941dd42a18be21b3c1b0426f9c160a7422d4195970a0c740ca40f586a203d45c3847708f22e141e14195884603ee1f5807e81eb24140ca8b85170e0e2c1f38351015e00fc13782e716961f6444a837b01ea05c41d7845d0cd60f4c1e48ac7072a08cc2ad85df0542239407d41199d7a3b44145811885533b14154435f84e2142a128cb2f04a20d5c1af43db87b6134c26143439e460d0a214cb8508520b4a1a1c343086a3cba22fcf2306560c8479781fd1e1a0ba221ac48508be10d2286ced109ea1412285cec71db2103a282c28b0999130e26181b084f33af4252827908690bde243900105ed13fe282846d09f113f6563853689f3052420343ef87de1b12007c029001d13be0e7820880c3144c03044eb808e01341b1408f91d22b1c52e808f024d0e261938388826f0c9c09b44dd88f610d2265ca0912da24aa1f9c4f507e50ba676282e8882710740aa42e988de132a03ecb7f0e1601f216ccb8305d2153c16c42ff85fe0bb66dd8b811a6e348c20e812f05d90fce266841307e5082610484e489af37dc24c42a190e60a8226ac2dd1bee0c121c7c23701d90bb669b82ed071d101e273840689a300d422f831a841b04f41068da885ff36ec17f44cb899a0fcc22fc45f1db10f16193850b0525088e5c3857904450e3e165840b02a901f65bf8ab900f9072e13d81ca827b04f425083c5071e047a24cc1cf09ca09fc249c2090911074e6d381d31c150fde69b841d025d0fc648482d2831f063c20881a082cb05140b241a383460fc41fb81a8836721fc0d944899c16063a22dce13031103ae07584a1078a0e3c27542ff891237141e2820d1b5213aa02dc05b17050ab60aa82cb1b520ab422d8da680b72344597805b00d5047617f811c84cb064413240f7891203da1f9cef507e510d677a843486373bd418d44859de610d2187c493061d11be2498ede865b1214187413f9c5604fa13fce2b065902de05b8e0284eb02dc702400b816e002a0b6c16d04e906860b6827e82ab05b4700413d827a05520b3c13d02cd03ae07581548037006c5c14083802a020a0aec1750aaa2e1a061c1a1018504960ae8124878f11bc5c14027864e009a0e0c4ef170d01062bc83c68073242c0e04037807200da01ec03d008106560608b84823b0c0c0ca811c892f2b44124421d92220872244c0eb02cd08762fb821c85bb382c14e82dc88e320dc114412d958e04b2138c271012d0b965c1837505c90da61b48b8088df2cbc237403b80762572230c5df00c61a7a03cc5e300f111763ec889506b9116e1eb8b8084bf060412f4451970e) (ReplayFast.packedGroup 6 0x3b147058b850196045414e800b04ea1354186826f065a11bc26882791e463f4c03981fd1f5e086c04c403b9e1a090c78b8f2b043602a41c5812b032215d425183b700760b42054cfaf0762085c53382a2814f00140408a0d11a2018c02d80a7170a1212053c471075102667a68b8505ee3e6c242408181022e12031c5df00c60b7a030cb7f00c2019a03cc37f08860c9c1698425079a0f140e880af02be0a0c26d81bd089e15042a28078812f06cc5bf408197060204047c37f02e60e42045c53b071901f65bf8aaf0bc621fc01e822303f608dc03e870b015212dc3a880ef013219b4063862d0a5902262218da71a462e045c181fd1e1e38d475e8167027a09d417a814709aa12b419681f7064200145bf887f06f201f40658d3700c20ebc28382691e9a033424282e903ba3e6c1df816f090e0cdc2ba800e8103241455484e080e70de42ba800f02ea0f0a033c41716fd01862f181b501a618b4098402f83fa0fe2002caa9005e2e140028061170623445068905071615d406583bd058a019c11b823e80c300141a8802f08da0632017c905005e2e0c506839b11a22e141c58ac7000a0d4455481c100c2032c5c24061858a15ac0338b4b00e500be5c2838b158e2414002835115520ac41c68b4b099e01640308005170a0e34017835080c30b141a783fd0a0d01665338560807701645c0402f88f211dc0624005807600140a9814b15520be2002c005170623445c28aa9007600bc1018061073a08dc0e1406180760a1c271800517060bac33688a100b900be0028b8311a22e1401d80cf019a0bac554828707160f7c14c806101c2299c071839d048e08dc078821908aa087c044802f0115018601d828709c600145c182eb114219b402ec1e70835001669181671bee066475e8e35028e02dc01d8287170a138c030828d095a0cb420e82eb1142033c066866d1a6e2aa42a9848505620b3c1bf848b1f362d2c7d78fd3043600141588b4b14ce1c741004005812e2e1428f803b170a0b3c10d837f019e03342a9848b1fa63ebc1588b4b090a3e6c69181671bee066475e8e35028e02dc14384e300c20a34256832d05d619b47058e13000a00ec1438b8509c60b3c17582b116962284336808f00b9001679181fd1e9a00141eb808111422aa42548ac91296029c276879b12aa08d2040cdbd004a1264762846f09a20bdc17482791e1e04546d482910101025e768802105160be45638501006a152c0408f4d0bbe096c1d9878f0ed20282002ce0b0436348c0b38df703323af40a3832d1a6e03fc13f8ec508de134417b827908be0012047c2a1010101765c084a91592276c02e4059834e01640ce4081958e01ee085856a80f30c9c0e88227026d018620e8d371a4637fc07582fe80772dfc01d80e7170500ee01d855306f203b201dc03b170a2dfc0d6870103922e0c1c6817306a100ee01d80e716fd00ee3368ebd1a46059c6fb8199016e369c09e8305061a38d4256832d1e1e07dc5c1855304363ebc5bf803b053601e43478b851e9a35341bf838d02e63f4c1028d37066a3b14174807b1a6e2e141588b4b011e3f4c7a68b851d7a348c0b38df7033202dc09e8305061a38d4256832d03ee0204242804d00860c8c7cd8177064a05bc19b81fb090e382c1fc81a100c1023e15e8905158e023c1b98a1d0a7a03cc25e839280f73c8c0fe809680f33af469181671bee066405b8da7027a0c141868e35095a0cb478781f71706086c7d78b85071a01e47e9826316fe2e145c1838d00f20ac45a585e301a62ae448283c9011e049c1b9892b032601ec098862701c9098e79181fd1e9a0d9469b833505d2025a102cb850195025e17b8f9b090901e623b8479078500ee75e8d2302ce37dc0cc80b71b4e04f4182830d1c6a12b41968f0f03ee2e0c10d8faf00f2284c5048b851e9a0e341588b4b00762e0c03c8b85071a0dfc7a68ebd1a46059c6fb8199016e369c09e8305061a38d4256832d1e1e07dc2a9821b1f5e2dfc24680cd019e121469b822b1f360cd47e98ec505d2025c5c28b83142a0ac478785e301021b34354808707960b1a01dc11902e63f4c0658d37040a2b1c482808f11d2287452e803b06b2298453183bb0652079a102c3351e460aa40fe83bf1e2e3cac1d84173970a11dc23c83c2812f3c8c0fe82f681033f4c50a848d083a2e142428f9b1a6e3d3475e8d2302ce37dc0cc80b7027a0c141868e35095a0cb40fb844303f607f410283f11c160c941ed83ef034205bc6de8097066e1294131407997062dfc55c85e300f22e141588b4b120a2b1c1cf8173010211321e6c47708f20f0a1d8c487064a05ac19c83f284bb3ebc10d825c873337dc6d38e0b03422dfc21d8110803f29845318329003d08ee063822d04750dce55782f8831f348c69b8025031d0d7e335887505110cf639183f4866b348c20e814e86632e1c0ef80cd019e0f7a085c4c91142042a162c66b0589096e367825a859b1b3c19842c5912a079a12dc5f1059906260b38df7016e369c09e8305031210740b6424d88460ec20a7cdf71b4e04f46ff8b7f02da053c27284271bee1264272832307b508165068a15059106be6fb81cf0441066605b82f482ff077c10340ff9a460932012cd2307ed00166d48b7f1c1600140124021970206bc010402d83260e62010cb85005a2e1c1c5825b03be))) (q (q (ReplayFast.packedGroup 6 0xc6c19240a785960a3204dc09b1709026604c8b8680b7029c02d40b1831e03fa054c24d1709029e03c82ac8137077c0c684730785023e03c8dbd025e0ab40478b80802f0f0c1a9801681330e2c2ba800f03be05d41e140199bee348c0b38d37083a01e413a8dbd025e0ab41468b8105ea024c04b8e3506c2006204bc161067d024e08e833e803306bc00c83d709060622047c1cf082205b2045c153080d02260c0842f0269006e172801a80db21fc0364081943a19b4166402d920a00b203ecdf71702348c0b38dbd05f637fc69b802500b501e6075820c80eb051414381cb03160d02038cb85000a093406883a080db1ed42ee8436807b2e040b38dbd05f60ab471a803d04d100165c381df000901ae38e8b4914ce2b1c1fa4067913a079c336406396fe2e041eb8dbd1b5238d40b282be8017190400540619e4607f41df405d9b7a2e0420e818e80b7135c1eb814e80af05547094005800a2e1a01dc03b097e01d201ece3505de05946d3400b8c661b341d240058016001407a403b8c66128200fc0410a4d002e01d8005003e002c54880668077007c0e0801f170a022c00f8153003e002c5478a7f170a00145c188d1165e145c33680cf019a01ac115806c803f007c5c280ca803f00ec5bf800506022e0c5c2848500ae00ec5bf800506022e0c5c28aaf120a178c265887f007a002c03380610e162a1410388e9024207a41198a13143a241432684fd00e2007c319883701ba092c4e5814280af3d345c2803b16fe00141808f0f1c6a3af469181671b4e04f413a82f5028e34dc1d7828d095a0cb40fb8b831fa63c8c03e81fd04d20ba41df805703ae3ebc03182a91e2e3cac10d83b080af00ec5bf800506022e0c0fe8f231c6a348c0b38da7027a09d469b83af051a12b475e8f0f170a01f413482e9077e0bd40a3832d03ee0c847a6848702d60dfc7e98f9b01020cdc1548088807700ec5c280ca807700ec5c2833080772b1c124800500762aa41a48b8500ae0014103805a80af2b1c5548a1d120a158c5a4864d05ae01c4119863300f220dc06e89cb017e09b402b403b80762e14065403b800a2e141c5803b044615e42488aa909d60d2433681c50466002c02e800480773af46918167011e083413a82f505da0a341868e35095a0cb45c085fb085a2b1c5c2800506d22274392814b0076149c02084b10c8e23940cf408f82ca38d475e8d2302ce34dc20e80eb04ea0bd40a38145170a001416e84ad065a00ec198405d970618e450680df00ba106c1e38255017627fc0db403b811e2b1c7d78b851e9a107469b8f23120a3f4c71a80051d7a348c7cd821b05b619b40358b831e1e07f40fb82f705d209a401d815503f236a2035caa9000a2834597839b07520e1404887fd00d5023e5c28175032211d41e14089877e121c7cd832102de09647d183d306560f8c07b406380c602067918fd3000a025c04440798086013c0a840738bbe096a038ca1d03260d3c1088c17119a0ee411985f10d8e19b2035c6cd0c660d74450854904f500ee5c083d71a46059c6de82fb0596032c012400b800a002c07a4027838a0b72005c005001601bc5c2846303da01ac11c809480172e140058b7f01ce2e0c047806e801700ec5c1837f001601bc1f381728017009c482800b00e201bc01d8b8306fe05c2038c4fd04d62b1c5338b810196042c112406f920a04b2005c03b17060dfc0388171094e1074013806f04363ebc7878ed1051638d475e8e0b1a46059c002829d0016051c18b81f7170607f479183211f3634dc03987451b5204f40aa827509aa09a41378ec5055214041a18f1702ae3cac19c81690a363f2c122825d1f463d3412c40739a6e107410d8faf1e1e3b441458ebd1c16348c0b3829d0016051c18b81f7170607f41908f9b170236f41eb80eb004a09d426a82cb095a09a408c82a9077e3c5c0ab8f2b067205a428d8fcb048a09747d18f4d04b101c601d8f0f004e3b441458e351d7a382c6918167000a0a740058147062e07dc5c181fd1e460c844828f9b1fa610545c08dbd07ae032c17d802504ea135416584ad04d2046415483bf1e2e055c7958169066e064456381b880772834482848f155223440028b2f00de0f04079803b053619fc199827b1142017201dc005141a24141cd8b2f15520d8c1b3866c804f02bc0138b7f01020c04002403991a22cbc5068639155200e41a48a3f07821c0c07285df0bae097c1ca4027810200ec5c2822311a20e2c2bc80cb08a208dc2218a0d000a18e404d8aa900e2093c0398b81004e227433682d3058610241d58395054e0c441d383c706ce190420089f70ffa02c4262407391a22834002863908320a6c336836708c20d5a031c00506022dfa01dc081000a00ec3368b85141a0e2c0b88063170a00ec04080050cda0e0c5bf88d1165e283431c83891552083c51f83c1020a01e4121809306ce27fc320883713ee0a9c3fe832906b5018e5c087250812033406780bd16962b241ec84f2807700ec4828414807719b475e8e0b1a46059c002829d00162e046de82fb04ea13541868081170a3f4c7a688d1165e283431c838300c62dfc6d483d7023e0b2c137832d014e3c8c07a8e35028a09a40658ec5022a11bc13c84d1094a0d0c01d8ebd000a2e04040838316fe0f5c69181671b7a0bec6d4811f0596029c07a8e3504d2) (ReplayFast.packedGroup 6 0x42c01d82b70059013615b83fb003d00e65c28b7f158e0004010800503be01440548a2301a201fc26488a1007201340344051970a0e2c7a68b831e1a0d44022404d969606fa022c00116fe0a1c01081451a46059c6fb8199016e34dc20e8079060a0f5c6d4850302da088404b8e350076016c2868f23000a011400f4049821600e42b540479e4607f401a403d970a0e2c048401f9f360b9c00f4001800203d201ac28b006900ce768849f01cd005e0f7810b0aea15aa008c0cf019a0de42ba800f002d00061dd8b87000a000424d8033002200145638a1d00d62414046810f0c6624740da403396fe004424a8b81170a00045638b490102077c085856b095e04a404d402782fe01ea008c3bb170e00145c28001093600f410e8301120a2b1c1ba84230046009c16c8087036a24742ad88eb11ca004423f811701b20752013cb85007a0c0478780050002126c22f8d2302ce34dc20e807904ea0bd41ba81fd1e463d3414e8e351f36009c256809705c205bc019803d158e2abc1a4824908be1da4160807302160352019cda7008e1c2c557887f000a07ac2bc84910cda0d341be8032808f382c02b84e50a1a0184243805301323eba01ecb8700022e141ba803b170a2dfc0028001158e2aa41248349029605fc0f7828705d62d2c45080cd00b201c42108107067500e625783e4805f037c0294007800e00ba019c70b10fe291415983570bba0b7a00fc16f003d008e5c280ce800300041808b82803f0efc243805280032e0c0008b810c72007c0118b7f000a13c45c28b87019e0c4c0a2838b088600cc2938091085219b406685710ace107c50a80c30352042407f817c80472e0c01c8022803f00045c0802316fe2e145c18b871a46059c6de80dd04ea0bd46d4811f07ae029c71a84ad012e3b4414b8f4d1e1a107426f838b1a6e018c01e801f018a127c28683f90176121c0b5803b170a2e1c02980151f5d008e0118301170501065c28b870716077c04a846b08d20f0a01dcb8703be02542904023970e00045c08b7f07ae348c6de80dd02ce09d46d4811f014e0bd471a84ad02c20a7401d8e0b05fa139418781451e463d345c28b830c723c3400284df0716018c0628041053e0c4c22180cf012213343368429083e285405e80cd008e2e1418980cd0716110c214809116fe033c0a2857502ba03941db802306a610e413081a3068a0d1c15d40479f5e011c2788033018611f4293810905c615c40d4817901ee05f2023cb830c723e6c597816f00a6121c1df8f371e72280c554839706c501066918f0d00022e046de8f4d0076382c00284df1e462e140318e35053a03745bf83d71b52047c17e84e5003e3cac02084f1008e059c13a80a705ea12b40b0830f0a1a02f4181848702d6086c0b180bf010a020c069850f01323eba023cb7f028a10cc1ea8077085501067918f0d00022e045bf83d71a4636f406e816704ea36a408f80a705ea38d42568161053a00ec70582fd09ca0c3c28680bd1e9a2e1426f8063003e3cac181848702d6014c04c8fae807700045c0816516fd00ce0f881f3018500a65c3835303e9007e76881ba800300045c3400b8616084a000cb830076000400f80550e8a2b2459783e91556115c04e806d04a2092c25d89b30015000601d889d005201240788047000217ec44e8029000a011c5bf84f10e4a2b2410987af03560514019401f80aa2e14020804d170a227432381df003d01363368185018e028c29581df0a4d01065c280f30716015444e8725170618e4002826d0cda06140268051008212ac35e86af01de119c5078090809b09b402a8b8301d603540c2823a80032e1407c8001014614ac29381f10785011e026804707522e0a024c7dd039900a601d853901e2040c01480490bf62dfc00284f1113a1c9456482130f5e06ac0a2803280932e1407c8001014614ac29381f1078500a63368b830bf628345c18b2f09be2e1411c889d0e4a2b2431c840500ca1d7407c8001014a027c0518243070200a402489fd015604e41db8962805308cc11a80290d4a02b455888810482291c05c815880532e14119840300520f0a082c353032101965978b7f113a1c94564863900ca084c3d780d504a206ac0a28183156205e407b836c820700ec26f8b85113a1c9433387dd0c8e0d7425c840d105e2d1441981050206077c00f4103970618e4128813302050416367852e82072e0c59780d504a2233c1b789f5048501060ef804109ed03fe15c80f78bce0a3a078c66d01e22e0a079c89d06ba0f640f0852881e317ec13682f3045a046c07c8371018d02460488b8480cb1b3c2f782df00ca1eba029cf9b0436014a048c313075900ee5c281eb0af219b4065822308a208dc2fd8b8300762e0c50684088077125c554824f07521d741a480910076220443d81da81df031c11683b481d721fc14440e785161372017c0c50a0a039c0b78339017e021404180d30a36121c017828b065d039e0fe82e681cb0abc2b784490205014e19c84128027193444a848100260d2c50e853f059a044c368895312b6255c4a38053079e0ad41b78543030e233c53882d481c72e046de83d70221037e0308486802b077c2578190800f04941388ec7000d0046008801504ad03760b382fb0419034e7e58276818b3b1c23740bf9fa609f205ec1f7060d00d601a83208177)) (q (ReplayFast.packedGroup 6 0x19ac44a8377021a2d2c2b38059087a0e840d282d302f2108c1a38196801b000c057800300422e04439866b0fb21d6444c886c800700040018b85001611dc23c83c2801700040af8005170a0c740048b850716077c14c810d050205042b8854d087900260028001063a136414940078002057c5c2838b000a0c740ef80e90a760a64086828309f215c427d843c8007117c0028b8500022dfc001849b007a2e0c06680cf0456022c02f834700022dfc002808b02a6139c17581df050e08f40648031020e151c2b382848007008400284df170217ec0008b8516fe2b240a9838b05d6077c143853b1142050413280fd042a29941b58067016a1162000cb8501962e1c5c2800b17060dfc2a98009000a0c6418f81e5062624245638003041617c45a48001058a03b42b54001800237dc0028009170a0c4c00184951a6e348c20e808f1b7a00940b380b700f20c140058b830aa62fc416482e5036208847878319063e07944848ac7041617c400c8b491e9a086c71a802702fe147c007807d1b4e3ebc16d8e0b07323e6c2228006801700240028b8506320c4c4848ac70006082c2f88a1d006e1934474806b1692061c4f0818101b60f0a001cb8501962e1c00581fd001200145c2831900020c7c0f28d2302ce37dc05b841d1a6e01e41828f2306262b1c0108ed11e9a24240bf851f1f5e382c1d1800f1f36003455583e9079e36f402e8e35004a04fc049805b09ea00d40b78053090e0184019801107320024484800506262b1c000825315560f3c18c831f03ca154c2288b4b071600845f8876d002e000c336828900350036000800500122e141898021003a00040028009170a0c4c563800b02fe0b6c18c831f03ca154c2288b4b00b208cc1c5802117e224245bf8145050e00340598101079e0d5400d83c302f6041c025400d9a46059c0008df7033202dc20e8d3700f20c140028009170a0c4c005851f1c160e8c6d4850300422dfc1eb8221012e035c0068f9b02fe3ebc0fe8f231da20c647a68e3500ea008c07184f5006a00ba007cb850909002e7868b83170a0024002831900020c7c0f28d23083a34dc7918313158e0084484800b15560fa41e78dbd1c6a009402d800f01c2004c5c281050199004e7d78029008600b2007c0011bee348c0b380b7000a00245c28313083a34dc03c8305158e24240058aab079e38d40498f0d1da212b401083e91b7a009402d837b17063d340078b850029003e7d780410099002e5c28f0d0012001418c80011a46059c6fb80b7083a34dc03c83051e460c4c56380211da23d34484819916fe36a400e83d7028a140c0b68221012e003c0008b7f000a00245c2831300422b1c18c87250bf6227403a875900160d02007c0a106f6003c1e783550276004c5c281e30785004e7d7801f007d003e000800500122e141898021003a3c345c1838b1e9a00547d7804480132e1c00480050936003a008c41d1a6e10c42258df71a46144c08881d30161002626f8b83001e00240028011003a011a008cac7000a2e0422f83690e4a22742fd8b7f02960a94143814c801f137c0078b85000a0044211837f01f5004600782c5158e2e1400480e117060e2c0088aab03fe0d7c1e781df045a035432382db077a0152008c0010012008400e8004801f137c5c281df000a003c2a9842306fe0b4c0bf82f11f5e0f44008400f883a2e140008021000a002400e8e35158e003c7d782db00a201f401c80131e4500e60008f0d0042001400e8b8301c200a4021802c805300046fb8d2302ce02dc20e8d3700f238d41828093095a14347a68217003e0102007c38b03be15d40ba800f0785008e104848904fd00261ff8b87170a00247d7801480132e1c5c281df001200e400280130aa6108c1bf82f107a20b4a009c66d17062aac00982b70716077c01d804f045212ec507802305a603341d08029158e23a4117403b8716077c5558b49158e2874166856b071e071a009c1df061211a423583c280132e1c5c28039002600245bf4027892a2e0404080268013002424a8b81158e2d24040804880272e1c5bf8b8300de015c5c28ac711d212545c0803b187e2d8c335801280af2e143268b490002008401b8ac711d228741a5803b16c62d7444a866b08ca0224091833c8077042c00a8081027100e65c3803b000a126c01c403b80722e0c01d8047958e2e143368005007a285425d8aab03be057406780cd05b60f7c15b80d5059a0a245108a1904e621f444181d880770d4401c8b85000a00f420f8b7f0716110c21481df050e057414c803b16fe0a1c002814509920abc133403b97022b2416d8ac716fe00145c083690bf61c9444e806702960a9405a82aa807300145c2838b0072108c1698a2300fe00460008b8507160714002866d08460b4c51182cd1e9a2b1c0108ed11a46059c6fb80b71a6e107403c83051c6a077c24281ef002212b40498f9b169615ac0138067029e36f427a8047073200be0b78033005d00e60378b85071600e45558ac7170600ec61f82c503fe0d7c0ef83ed0c8e015c02a403b80722e0c7868b851e9a00045558d2302ce37dc05b8d37083a01e41828e35095a024c01d814f0a1a01340204057898214a42b5405586be0b143358aab158e0adc2238543046e03b416d40518bf61c9444e806709550136791804c807700041c58aab0042) (ReplayFast.packedGroup 3 0x170a03045c38001000611dc23c8b850785000e0038001170a0e2c001800509be06541c381df058a2e0c0ad835f088d001e0008b85000e11dc23c83c2800f002c22f8003801a000c0038005000206545c18a7f00222e141c5800103be0a64002831d16fe03a40a484e707ce002427c849d0056142446a843d09d20a52003cb7f000d00360018b81000222742fd8a910335000e0018005000206545c18b850002000c18a800d09be0e1c162835f158e0b6c118400d800600340078011800211dc5c284790785003e0028b8500022dfc27f8149063a139c56384f90a1213ec16d80e90716)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x408a40400a00000800000a000000004000000008000000820000008000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x408a40400a00000800000a000000004000000008000000820000008000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x408a40400a00000800000a000000004000000008000000820000008000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [27, 53, 59, 87, 122, 157, 159, 183, 205, 207, 218, 226, 229, 231, 235, 242] 0x408a40400a00000800000a000000004000000008000000820000008000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 13 ≠ false
    have hv : Q7.OrbitH7.ext p d 13 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
    exact (j15.mp hpred)
