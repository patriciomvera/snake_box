import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x17e2ec4f83f)) (.fork (leaf 0x1ba1742a81d) (leaf 0x128820))) (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1f63746d85b)) (.fork (leaf 0xf61d439853) (leaf 0x115623444))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1622a452889) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ae35469893)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x13a2340e80d)) (.fork (leaf 0x1b627c4d88b) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ea39452865)) (.fork (leaf 0x1021e43a869) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xb615429843) (leaf 0xcb58f240)) (leaf 0x1ee2fc5b8a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1b232463889)) (.fork (leaf 0x1c61ac32863) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3283505a09c13025442014) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ba3546685d)) (.fork (leaf 0xfa1d439865) (leaf 0x124e42274))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xbc5712e0)) (leaf 0x1762dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xf21a432829) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x20238440861)) (.fork (leaf 0x1822844e899) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x114a27)) (.fork (leaf 0x18624c41803) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x12581a)) (leaf 0x17e2ec5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 7 6 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 74 [76, 78, 66, 90, 106, 10] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 3 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ca334648c5)) (.fork (leaf 0x10aa13) (leaf 0xeadce252))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ee35c5b877)) (.fork (leaf 0x12e25449883) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1e61ec39853) (leaf 0x138840))) (.fork (.fork (leaf 0x101147) (leaf 0xb355f2bc)) (leaf 0x17a2b45288d)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xe21a433865) (leaf 0x105603262))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x15a29416825)) (.fork (leaf 0x1be2fc5089f) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1d239c728c9)) (.fork (leaf 0x104a07) (leaf 0x140850))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xd2d9e33a)) (leaf 0x1722dc5a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xea1a432845) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x79072)) (.fork (leaf 0x1722644a889) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1e6394718c3)) (.fork (leaf 0xf21dc33837) (leaf 0x12be50278))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xc3d802fe)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x110619430))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x14227c4e89b)) (.fork (leaf 0x16a2b4528a3) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x15a2444688b) (leaf 0x144681286))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xdfdb824c)) (leaf 0x1fa2f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(prev h 0 7 (by decide))⟩,(up h 86 [82, 94, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(prev h 9 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 5 5 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(inc h 13 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1a632c61883)) (.fork (leaf 0xc217c2d84f) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x16224447889) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1f636c698cb)) (.fork (leaf 0xee1cc31833) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x105145) (leaf 0x1d239c728e3)) (leaf 0x1762b45588b)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1ce1dc33847) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x13e25c0f817)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ce38c63867)) (.fork (leaf 0xfe1ec3986b) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x101153) (leaf 0xcf597242)) (leaf 0x3d85f0b816e2c84b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xe61ac31823) (leaf 0x12d82a))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x4e01c)) (.fork (leaf 0x16e27c4b893) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x116a2b)) (.fork (leaf 0xf21d432835) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xc05792f0)) (leaf 0x1e62d459893)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1be35c63897)) (.fork (leaf 0xda1ac2582b) (leaf 0x10de14266))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1c629451883) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1ea3cc71873)) (.fork (leaf 0x11e23445883) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xdcdb2362)) (leaf 0x3e85f0bc1762c85503a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(inc h 8 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(prev h 4 5 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 53 [54, 37, 21] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(prev h 12 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1ce35c648c7)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1aa2744a893) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x1398c2))) (.fork (.fork (leaf 0xa212422809) (leaf 0x11b806)) (leaf 0x1822c4568a9)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ea35462895)) (.fork (leaf 0xf21a433849) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xea1cc1a833)) (.fork (leaf 0x17e27c4781f) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1021fc3b83f) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xd65a5348)) (leaf 0x1161b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1c234466891)) (.fork (leaf 0x1ca1b432825) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x12620c09803)) (.fork (leaf 0x1b62744d893) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ca38c628a5)) (.fork (leaf 0x104177) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xe214427811) (leaf 0xc758730c)) (leaf 0x1ea2e45a835)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1f23646b859)) (.fork (leaf 0x108a0f) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1f23d4798b5)) (.fork (leaf 0x15a2744680d) (leaf 0x146685508))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0xe2dbe24e)) (leaf 0x1fa2f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 10 7 (by decide))⟩,(bitC h 27 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 6 5 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(inc h 14 4 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x2023045f8a1)) (.fork (leaf 0x10315d) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x11318f) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1be36c6585b)) (.fork (leaf 0x1e61d439833) (leaf 0x11762726c))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1ba36c6a8d3)) (leaf 0x1d22c454889)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1b635469853)) (.fork (leaf 0xd219c23827) (leaf 0x1308b0))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0xba1540e815)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1d239c71867)) (.fork (leaf 0x1021e42c839) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xe615429813) (leaf 0xcd593242)) (leaf 0x16e29c4b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1d232462889)) (.fork (leaf 0xd619c31823) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x7a0e41a833) (leaf 0x5)) (.fork (leaf 0x16e2644b893) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1ea1d439865) (leaf 0x126645274))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x11d80a)) (leaf 0x1762d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1be3646b8c7)) (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x2782f03e04007a0e81601c) (leaf 0x2023c440871)) (.fork (leaf 0x1c22844e891) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x2023c4688b1)) (.fork (leaf 0x19224444809) (leaf 0x142854))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xdbdb035e)) (leaf 0x3e85f0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(bitC h 45 0 1 (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 8 3 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 30] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 22, 14, 62, 94] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(prev h 12 4 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x3883906a0c818a30842044)) (.fork (leaf 0x1021842e851) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x2023e4748b9)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1e61cc31833) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xb5563234)) (leaf 0x3b05e0b015a2a84602c)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1ea3646a895)) (.fork (leaf 0x1d21a433865) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x620bc1682b)) (.fork (leaf 0x1be2fc4f897) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1f23a473869)) (.fork (leaf 0x1021f43685d) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xd4da2246)) (leaf 0x1722dc54839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xea1b432845) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x640a813024043084)) (.fork (leaf 0x13e2744d893) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1d239471865)) (.fork (leaf 0x1ee1dc39837) (leaf 0x12de54278))) (.fork (.fork (leaf 0xe214427849) (leaf 0x11f88e)) (leaf 0x1722d452895)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1b235c6a899)) (.fork (leaf 0xfa1b435865) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x15a2744888d) (leaf 0x145683504))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xe0dba24c)) (leaf 0x17a2ec5683d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 1 4 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(inc h 10 4 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 13 7 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1aa334628c3)) (.fork (leaf 0xbe16c2781f) (leaf 0x1298a2))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1a224446889) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1b632c4d85b)) (.fork (leaf 0xf61cc31853) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xb155b2b4)) (leaf 0x1da2b4558a5)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1e635c69893)) (.fork (leaf 0x398370680ce18823026) (leaf 0x103e00260))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1422741081d)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1f61ec3585b) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xd159b244)) (leaf 0x1822e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1a23346588d)) (.fork (leaf 0xea1b434865) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x6704e)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1ea1d432855) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x11e88c)) (leaf 0x1762dc59833)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x134838))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1ba3544e895)) (.fork (leaf 0x1c62ac51883) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1e638c69873)) (.fork (leaf 0x19623c45883) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x12689c)) (leaf 0x1822f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 0 3 (by decide))⟩,(up h 86 [85, 82, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 9 4 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x38c398670c818e30843046)) (.fork (leaf 0xce19431823) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x1aa2744c895) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xd214424809) (leaf 0xb956b236)) (leaf 0x1822c456831)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xe21a432849) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xea1942a845)) (.fork (leaf 0x14227c4e891) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x12622c41803) (leaf 0x1418d2))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xd85a9248)) (leaf 0x17a2ec5989b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1a233448851)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1322240c809)) (.fork (leaf 0x1762744d81b) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1d239452865)) (.fork (leaf 0x1021e43b875) (leaf 0x13e84c))) (.fork (.fork (leaf 0x102151) (leaf 0x120890)) (leaf 0x17e2e45b897)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1f637c6e8db)) (.fork (leaf 0x1021c434851) (leaf 0x114621440))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x15229c52889) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x10f18d) (leaf 0x148689288))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xe3dc024e)) (leaf 0x17e2ec5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 2 5 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 11 4 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(bitC h 39 0 0 (by decide)),(pinD h 7 1 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 14 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1141bf)) (.fork (leaf 0x2b83703e0600ba1682a04c) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x1e61ec3a873) (leaf 0x1368bc))) (.fork (.fork (leaf 0x18a19422843) (leaf 0x1ba36c668cb)) (leaf 0x1d22a452889)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xee1a433827) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1021e434859) (leaf 0x13466127c))) (.fork (.fork (leaf 0xb615429813) (leaf 0x121812)) (leaf 0x17e2dc4b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1a232462889)) (.fork (leaf 0xe61ac33863) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x10e195) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xea1cc32855) (leaf 0x125643484))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xbd5732e4)) (leaf 0x16e2d459893)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1d21a432849) (leaf 0x1338b6))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xee1cc33863)) (.fork (leaf 0x1422744c821) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x2023c4778e9)) (.fork (leaf 0x13224444809) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xdb5af24a)) (leaf 0x1762cc5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(bitC h 30 1 3 (by decide))⟩,⟨(low h 46 [45, 48, 42, 38, 62, 110] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 3 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 12 3 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1ca354668c5)) (.fork (leaf 0x1021842f851) (leaf 0x12a824))) (.fork (.fork (leaf 0x820c417811) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1a625449883) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xe618c29833) (leaf 0x11de34270))) (.fork (.fork (leaf 0x107147) (leaf 0xb4561234)) (leaf 0x3b05e0b015a2904602c)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1b235462895)) (.fork (leaf 0xd219c32849) (leaf 0x105e04406))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x7e0dc17827)) (.fork (leaf 0x13e26c4b81f) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x10b127) (leaf 0x1d239c72869)) (.fork (leaf 0x1021f43d85d) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xb215422815) (leaf 0x123896)) (leaf 0x1822e45b839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1ca1a432845) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x610a212422843084)) (.fork (leaf 0x1b22844c889) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1e639c718c3)) (.fork (leaf 0xfe1dc39837) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xc4d82302)) (leaf 0x1ea2f45c8b5)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xe21b435865) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x19a2744688b) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xe05b924c)) (leaf 0x17a2ec5689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(inc h 1 2 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 5 (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 5 7 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 13 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xc217c2781f) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x14224446889) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1e61dc39853) (leaf 0x1378be))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1ee3cc738e3)) (leaf 0x1622b45588d)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1b635c69853)) (.fork (leaf 0x1ce19c23827) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ce31c53867)) (.fork (leaf 0xf61cc3585b) (leaf 0x13766727e))) (.fork (.fork (leaf 0xb215429845) (leaf 0x122894)) (leaf 0x2f85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1b63346588b)) (.fork (leaf 0xea19431845) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x720d412815) (leaf 0x5702e)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x2023846f8d1)) (.fork (leaf 0xfa1d432835) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0xc157b2f4)) (leaf 0x1762dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xf61ac2582b) (leaf 0x10e615266))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1422744c895)) (.fork (leaf 0x1c629c51883) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1ea3cc59873)) (.fork (leaf 0x15623445883) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xdd5b3364)) (leaf 0x3e85f0bc1762c85509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(prev h 4 7 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(prev h 12 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ae31c61847)) (.fork (leaf 0xe619c32863) (leaf 0x12b826))) (.fork (.fork (leaf 0x102131) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1aa25449815) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ba36c6689d)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xd212422809) (leaf 0xb8569236)) (leaf 0x1622b454831)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1aa3144a855)) (.fork (leaf 0x1d21e434867) (leaf 0x10960b414))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x1722dc1c837)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1da394668ad)) (.fork (leaf 0x2022043c841) (leaf 0x13be704de))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x124898)) (leaf 0x17e2f45d89b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1e234466891)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x18620c21803)) (.fork (leaf 0x1b62744d88b) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ca38c52865)) (.fork (leaf 0x108177) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xc8589310)) (leaf 0x16a2944a835)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x3b03e0700d91a83204c058)) (.fork (leaf 0x1021c436851) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xa611421803) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x19a2b44680d) (leaf 0x1448d8))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xe35bf24e)) (leaf 0x1822fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(bitC h 23 0 0 (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 2 3 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 6 7 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(low h 108 [106, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 14 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1c631461883)) (.fork (leaf 0x10815d) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1f23dc738b7)) (.fork (leaf 0x12223c46889) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1f637c6d85b)) (.fork (leaf 0xf61dc39833) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x102145) (leaf 0x1be36c6b8d3)) (leaf 0x3a05c0b015229852028)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1e635469893)) (.fork (leaf 0x1ce19c31827) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xea1541a815)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1de39c71867)) (.fork (leaf 0xfa1ec3986b) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xce595242)) (leaf 0x3d85f0b816e2984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1d234464889)) (.fork (leaf 0xe619c31823) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x720d419815) (leaf 0x7)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1be36c6b85f)) (.fork (leaf 0x1ea1d439835) (leaf 0x126e4648a))) (.fork (.fork (leaf 0xa213c25847) (leaf 0xbf57723a)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1be3646b897)) (.fork (leaf 0xf61b43584b) (leaf 0x10d613266))) (.fork (.fork (leaf 0x10813d) (leaf 0x2023f44087d)) (.fork (leaf 0x14e29451883) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ee3d479873)) (.fork (leaf 0x19226444809) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0xdc5b1360)) (leaf 0x3e85f0bc1762a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(bitC h 45 0 3 (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 8 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(inc h 4 3 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(prev h 12 5 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ae324638c3)) (.fork (leaf 0x1021842c821) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1aa2644a893) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1c23746d89d)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xb212423809) (leaf 0xb6565234)) (leaf 0x3b05e0b015a2a85202c)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1b23544a855)) (.fork (leaf 0xe21a433829) (leaf 0x10760740c))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1622b41882d)) (.fork (leaf 0x1be27c4b81f) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1d239c54869)) (.fork (leaf 0x1021fc3d83f) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xd5da4246)) (leaf 0x1f22e45b839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1e2344668c9)) (.fork (leaf 0xda19422825) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1b627c4e89b) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1da39471865)) (.fork (leaf 0x1ee1dc33837) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xc214427811) (leaf 0xc6d8623e)) (leaf 0x1ea2e45a895)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1c23646b859)) (.fork (leaf 0x1da1b435865) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1da394568a5)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1f23d4798e5)) (.fork (leaf 0x19a2b44888d) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x12789e)) (leaf 0x17a2ec4e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 1 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 10 6 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 6 4 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 94 [93, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ca354628c3)) (.fork (leaf 0xfe17c2781f) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1a228448889) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1e61ec39863) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0xb255d2b8)) (leaf 0x17a2c4568a5)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1e636c698c3)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x131832))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x7a0d416825)) (.fork (leaf 0x17e2844f897) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1e23a4738e5)) (.fork (leaf 0x10117b) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xd1d9c336)) (leaf 0x1722dc5a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ba3346288d)) (.fork (leaf 0xda1a432825) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x73066)) (.fork (leaf 0x1b22644b889) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ce394718c3)) (.fork (leaf 0xf21dc39867) (leaf 0x13c848))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xc357f23c)) (leaf 0x1e62dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1be35c4f897)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1e634c59873)) (.fork (leaf 0x1962ac45883) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0xdf5b724c)) (leaf 0x17a2ec5a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(prev h 0 5 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(bitC h 60 0 0 (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(prev h 9 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 5 4 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 13 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x19231c62889)) (.fork (leaf 0xd619431843) (leaf 0xf15db256))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x10ea1b)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xf21d439855) (leaf 0x13a844))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xba56d236)) (leaf 0x1622b448831)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1d21c434865) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xea1cc2a853)) (.fork (leaf 0x1c22844f89d) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3dc3f8780ef1d43385706e)) (.fork (leaf 0x18622c41803) (leaf 0x13de74282))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xd95ab248)) (leaf 0x17a2ec5589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ae354698c3)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x19222424809)) (.fork (leaf 0x1b627c4d893) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1da39462865)) (.fork (leaf 0x1021e43b859) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x107151) (leaf 0xca58d240)) (leaf 0x16e2cc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1f63746d8d3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x114e22442))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x1722a453889) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xe45c124e)) (leaf 0x17e2ec5b83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 2 7 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 119 [120, 117, 127, 103, 87, 55] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 11 6 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(inc h 7 4 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 14 7 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0x2b83703e0600ba1682601c) (leaf 0x1288a0))) (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1f23d4728d5)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ba36c4d85b)) (.fork (leaf 0xf61d439833) (leaf 0x13683c))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x1722a452889) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1b6354698c3)) (.fork (leaf 0xee1a433847) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1ca31452865)) (.fork (leaf 0x1021e43a859) (leaf 0x133e604be))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xcbd9031e)) (leaf 0x1ee2fc5b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1d232463889)) (.fork (leaf 0xe619431823) (leaf 0x12c828))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x2023fc778bf)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ba3344e85d)) (.fork (leaf 0xfa1d439855) (leaf 0x125643274))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xbcd722e2)) (leaf 0x16e2d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1d21e434865) (leaf 0x133836))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xda1ac32863)) (.fork (leaf 0x1c22844e899) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1161ef)) (.fork (leaf 0x18628c41803) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x12589a)) (leaf 0x1f62fc5d8ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(low h 46 [45, 48, 38, 62, 14, 110] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 7 7 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(prev h 3 5 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ca354648c5)) (.fork (leaf 0x1021842f859) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x2023e47a8e9)) (.fork (leaf 0x16625449883) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xbe0fc0f81b) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1e61ec39833) (leaf 0x1388c0))) (.fork (.fork (leaf 0x104147) (leaf 0x11a804)) (leaf 0x1da2f4568a5)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xf21a433865) (leaf 0x105e04262))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0xea1941a825)) (.fork (leaf 0x1be2844f81f) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1d239c728a9)) (.fork (leaf 0x1021f43d875) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x123816)) (leaf 0x1822e45b8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xd219422825) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x2102202402803004)) (.fork (leaf 0x1b22644a889) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x14218410819) (leaf 0x1e6394718a3)) (.fork (leaf 0xfe1dc39867) (leaf 0x12c651278))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xc4581300)) (leaf 0x17a2e45a895)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x15a2744688b) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xdfdb836e)) (leaf 0x17a2ec5a83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 47] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(pinD h 1 0 (by decide))⟩,(up h 86 [82, 94, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 48, 80] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 5 6 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(prev h 13 5 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1c632c61883)) (.fork (leaf 0xc217c2d81f) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1a224447889) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1b634c6585b)) (.fork (leaf 0xee1cc29833) (leaf 0x13783e))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ea3cc728e3)) (leaf 0x1762b45582b)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1b635c69893)) (.fork (leaf 0x1ce1dc33827) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x4207c0e81b)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ce38c53867)) (.fork (leaf 0xfe1ec3585b) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xba1642a853) (leaf 0x122814)) (leaf 0x3d85f0b816e2c853036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1b6334658c3)) (.fork (leaf 0x1c61cc35863) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x5602c)) (.fork (leaf 0x1ae27c4b893) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x2023846f8dd)) (.fork (leaf 0xf21d42a835) (leaf 0x128649276))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xc0d7a2f2)) (leaf 0x1762dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1ee37c6b897)) (.fork (leaf 0xf61ac3182b) (leaf 0x10de14426))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1da3345688d)) (.fork (leaf 0x16629c51883) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1ea3cc69873)) (.fork (leaf 0x13623445883) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xf61742d853) (leaf 0xdd5b324a)) (leaf 0x2f85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(prev h 4 6 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(inc h 12 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1ce35c638c3)) (.fork (leaf 0xd619c32863) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x2602c0380400620b014010) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1aa2d44a893) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x12163b272))) (.fork (.fork (leaf 0xb212422809) (leaf 0xb7d68236)) (leaf 0x1e22c4568a9)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ea35462855)) (.fork (leaf 0xf21a433829) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0xee1cc1b833)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13be70280))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x124818)) (leaf 0x17e2f45d8ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1c234466851)) (.fork (leaf 0x1ca19422825) (leaf 0x12f82e))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x14620c11803)) (.fork (leaf 0x1762744d88b) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ca38c62865)) (.fork (leaf 0x106a0b) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xc7d8830e)) (leaf 0x1ea2f45a835)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1b235c4c859)) (.fork (leaf 0x1021c436869) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x19a2744680d) (leaf 0x144858))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xe2dbe37a)) (leaf 0x17a2b44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 24 [22, 20, 32, 8, 56, 88] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 2 2 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 93 [94, 95, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(prev h 6 6 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 14 4 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1a631461883)) (.fork (leaf 0x10615d) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1f23dc798d7)) (.fork (leaf 0x11518f) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1f637c6d89b)) (.fork (leaf 0xf61dc39853) (leaf 0x11762744c))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1ea3cc6a8d3)) (leaf 0x1d22e454889)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1e6354698c3)) (.fork (leaf 0xce18c23827) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x13a2540e815)) (.fork (leaf 0x1422744d895) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1de39c718a7)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xcdd94242)) (leaf 0x3d85f0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1b234464889)) (.fork (leaf 0xe619c31843) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x720d419825) (leaf 0x85)) (.fork (leaf 0x16e27c4c897) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1be36c6b89f)) (.fork (leaf 0xea1cc2a835) (leaf 0x126e46274))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x11d88a)) (leaf 0x1762d459893)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x102169) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x10313d) (leaf 0x2023e440879)) (.fork (leaf 0x14227448821) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x15226444809) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xdc5b124a)) (leaf 0x3e85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(bitC h 45 0 2 (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 8 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(bitC h 29 0 1 (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 12 5 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1151c5)) (.fork (leaf 0x1021842c851) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x2023e46c8b9)) (.fork (leaf 0x16a2644a893) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1e61cc29833) (leaf 0x11f637270))) (.fork (.fork (leaf 0xa212423809) (leaf 0xb5d64234)) (leaf 0x3b0580ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ea3646a855)) (.fork (leaf 0xe21a433849) (leaf 0x107607262))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0xda1ac1682b)) (.fork (leaf 0x17e27c4b81f) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1d239c64869)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xd55a3246)) (leaf 0x1722dc4c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1c2344668c9)) (.fork (leaf 0x1ca1d436865) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x17627c4e89b) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ea3b4728e3)) (.fork (leaf 0xfe1dc33837) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xc658523e)) (leaf 0x1ea2e45a8a5)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1b235c6a859)) (.fork (leaf 0xda1ac3282d) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x19a2744888d) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0xe0dba372)) (leaf 0x1fa2f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(bitC h 33 1 4 (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 1 5 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 10 5 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 6 3 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(prev h 13 7 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ca334628c3)) (.fork (leaf 0xfe17c2d81f) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x16228448889) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1f636c4d85b)) (.fork (leaf 0xf61cc31833) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0xb1d5c2b6)) (leaf 0x15a2ac4682d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1e635c69853)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x14227c1081f)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x2f43e83f07c0f61c82d03a) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xd1d9c244)) (leaf 0x1722dc5a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x19a32c6288d)) (.fork (leaf 0xda1a432845) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x6a054)) (.fork (leaf 0x1722644b889) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1e639c728e3)) (.fork (leaf 0x1ea1d432835) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xc2d7e23c)) (leaf 0x1e62dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x1348b8))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ea3545a895)) (.fork (leaf 0x1c62cc51883) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1e638c59873)) (.fork (leaf 0x19626c45883) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xdedb624c)) (leaf 0x1822f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(prev h 0 4 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 61 [62, 63, 57, 45, 29, 125] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 9 5 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 5 3 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(inc h 13 3 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x10d1c7)) (.fork (leaf 0xe61ac32863) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1aa2d44c895) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1c23746a8cd)) (.fork (leaf 0xf21d439865) (leaf 0x12363f272))) (.fork (.fork (leaf 0xd216424809) (leaf 0xb9d6c236)) (leaf 0x1e22c456891)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xe21a432829) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1822844f89d) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1da3345686d)) (.fork (leaf 0x14622c41803) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xd8daa248)) (leaf 0x1f62f45d8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x390360680ca18822024) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0x15222414809)) (.fork (leaf 0x17627c4d893) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ea3b472865)) (.fork (leaf 0x1021e43b869) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x104151) (leaf 0xc9d8c240)) (leaf 0x17e2dc59897)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1be3746d89b)) (.fork (leaf 0x1021c428831) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1622a453889) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x13e2444788b) (leaf 0x148689510))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xe3dc037e)) (leaf 0x1fe2fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(bitC h 34 1 0 (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 2 6 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 11 5 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(inc h 7 3 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 14 6 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x2023045f8b1)) (.fork (leaf 0x10215d) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x11018f) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1be36c6589b)) (.fork (leaf 0x1e61d439853) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1b235c6a8d3)) (leaf 0x1722c454889)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1b635469893)) (.fork (leaf 0x1ce1dc34867) (leaf 0x130830))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x7a0d40e815)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1d239c718a7)) (.fork (leaf 0x1021e434839) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xe615429843) (leaf 0x121892)) (leaf 0x1ee2fc5b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1b232462889)) (.fork (leaf 0xd619c31843) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x2023e478881)) (.fork (leaf 0x10f195) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1c237c6d89f)) (.fork (leaf 0xea1cc32835) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xbdd742e6)) (leaf 0x1e62dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1b235c69897)) (.fork (leaf 0x1d21a432829) (leaf 0x10c611266))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xf61cc35863)) (.fork (leaf 0x1822844e891) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x2023c4748b1)) (.fork (leaf 0x15224444809) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xdbdb024a)) (leaf 0x1f62ec598ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(bitC h 45 0 0 (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(prev h 3 7 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 12 4 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1aa33462845)) (.fork (leaf 0x1021842e859) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1a625c49883) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1e61cc31853) (leaf 0x11e635270))) (.fork (.fork (leaf 0x10c147) (leaf 0xb4d62234)) (leaf 0x3b05e0ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1b235462855)) (.fork (leaf 0xd219c32829) (leaf 0x106605262))) (.fork (.fork (leaf 0x820e41a819) (leaf 0xee19c1b827)) (.fork (leaf 0x13e25c4781f) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1e23a473869)) (.fork (leaf 0x1021f43d83d) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xd45a1246)) (leaf 0x1f22e45b8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1ca1a432825) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x2402803004003004)) (.fork (leaf 0x1b22e44c889) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1e639c718a3)) (.fork (leaf 0xee1cc33837) (leaf 0x12d653278))) (.fork (.fork (leaf 0xc214427849) (leaf 0x11f80e)) (leaf 0x17a2e45a835)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1f23646b8d5)) (.fork (leaf 0xe21b43582d) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0xda0f41680d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x19a2b44688b) (leaf 0x145683286))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0xe05b9370)) (leaf 0x1fa2f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(inc h 1 3 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 10 3 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 54] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(prev h 13 6 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x19a324628c3)) (.fork (leaf 0xfe17c2d84f) (leaf 0x129822))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x16224446889) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1f636c6585b)) (.fork (leaf 0x1e61dc39833) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xb0d5a2b2)) (leaf 0x15a2ac5288d)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1e635c698c3)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1f61ec3986b) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xd0d9a244)) (leaf 0x3d85f0b816e2c853096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1da344668cb)) (.fork (leaf 0xca18c22825) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x5b036)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x2023846e8d9)) (.fork (leaf 0xea1942a835) (leaf 0x12964b276))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x11e80c)) (leaf 0x1e62ec5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x10e615428))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x17a2d44e895)) (.fork (leaf 0x1662ac51883) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1ee3cc71873)) (.fork (leaf 0x15623c45883) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x12681c)) (leaf 0x1822f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 0 2 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 61 [57, 53, 125] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(inc h 9 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 102 [101, 104, 118] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ce35c63847)) (.fork (leaf 0xce19431843) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x107131) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x16a2744c895) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ba36c6685d)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x12263d272))) (.fork (.fork (leaf 0xb214424809) (leaf 0xb8d6a236)) (leaf 0x1822c456891)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ea3544a855)) (.fork (leaf 0x1d21a433849) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x104139) (leaf 0x20230440841)) (.fork (leaf 0x14227c4e899) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1da3945686d)) (.fork (leaf 0x20220430841) (leaf 0x141852))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xd7da8248)) (leaf 0x1f62fc5e8bb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1e234466851)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x12222408809)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x10a177) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0x120810)) (leaf 0x1ea2d452835)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1101d9)) (.fork (leaf 0x1021c436831) (leaf 0x11462126a))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1ce2dc53827) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x147e88288))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xe35bf37c)) (leaf 0x1822fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(bitC h 23 0 3 (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 2 4 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 11 3 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(bitC h 58 0 4 (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 14 5 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1c631c61883)) (.fork (leaf 0x10c15d) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x14224447889) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1e61ec3b873) (leaf 0x11862926c))) (.fork (.fork (leaf 0x103145) (leaf 0x1ee3cc6b8d3)) (leaf 0x1762b4558a3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1b635c698c3)) (.fork (leaf 0xee19c23827) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ee39c71867)) (.fork (leaf 0xfa1ec3585b) (leaf 0x13666527e))) (.fork (.fork (leaf 0x2a43482d0560a814c21012) (leaf 0xced96242)) (leaf 0x3d85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1d236464889)) (.fork (leaf 0xe61ac31843) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x87)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1be35c4f85f)) (.fork (leaf 0xf21d432855) (leaf 0x13b846))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0xbfd782ee)) (leaf 0x1762d459833)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0xf61b43582b) (leaf 0x10d613424))) (.fork (.fork (leaf 0x10b13d) (leaf 0x2023fc4087f)) (.fork (leaf 0x16629451883) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1f63d479873)) (.fork (leaf 0x1922a444809) (leaf 0x14167b284))) (.fork (.fork (leaf 0x102159) (leaf 0xdcdb224a)) (leaf 0x3e85f0bc1762c84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(bitC h 45 0 5 (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 45, 33, 9, 105] (by decide)),(inc h 8 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 90] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(prev h 4 4 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(bitC h 29 0 5 (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(bitC h 43 0 0 (by decide)),(inc h 12 6 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1ce324638c3)) (.fork (leaf 0x10218428821) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1fa3ec798db)) (.fork (leaf 0x16a2744a893) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x139842))) (.fork (.fork (leaf 0xd212423809) (leaf 0xb6d66234)) (leaf 0x2f0580ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ea3746a895)) (.fork (leaf 0x1d21c434867) (leaf 0x1328b4))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x720dc1a833)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1021fc3b85f) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xd5da4346)) (leaf 0x3703e0600b91682a04c038))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1a233464851)) (.fork (leaf 0x1ca1b432845) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x11620c05803)) (.fork (leaf 0x1762744d893) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ea39471865)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xc758723e)) (leaf 0x1722d44a835)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1b235c64859)) (.fork (leaf 0xfa1b43582d) (leaf 0x13583a))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x16e2a4538a3) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1f23d4798d5)) (.fork (leaf 0x19a2b44e88d) (leaf 0x146685286))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xe25bd24e)) (leaf 0x17a2d45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 1 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 10 6 (by decide))⟩,(low h 92 [90, 96, 84, 76, 124, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 6 5 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(inc h 14 3 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1aa334648c5)) (.fork (leaf 0x1be17c2781f) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1a22c448889) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xf61cc29833) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0xb2d5e2ba)) (leaf 0x17a2c45688d)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1e636c69893)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0xda19416825)) (.fork (leaf 0x17e2844f88f) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x1f23a4738e5)) (.fork (leaf 0x102a03) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xd259d338)) (leaf 0x1f22e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1ca1b434865) (leaf 0x12e82c))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x7506a)) (.fork (leaf 0x1422644a889) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ce394718a3)) (.fork (leaf 0xf21dc39837) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xc357f2fc)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x110619268))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1ee35c5b897)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x143856))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xdf5b736c)) (leaf 0x17a2ec5a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(prev h 0 6 (by decide))⟩,(up h 86 [88, 94, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(prev h 9 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 5 4 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(prev h 13 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1a232463889)) (.fork (leaf 0xd619431823) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x110a1f)) (.fork (leaf 0x1aa2744a815) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ba3546689d)) (.fork (leaf 0xf21d439835) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xbbd702de)) (leaf 0x1e22c456831)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xf21a432849) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xf61cc2d853)) (.fork (leaf 0x14227c4e821) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1131ef)) (.fork (leaf 0x14624c41803) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xd9dac248)) (leaf 0x1f62fc5d8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x7a0b40e80d)) (.fork (leaf 0x17627c4d88b) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ea39462865)) (.fork (leaf 0x1021e43b839) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x109151) (leaf 0xcad8e240)) (leaf 0x17e2dc53897)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1ba36c6589b)) (.fork (leaf 0x1e61dc3a873) (leaf 0x11562326a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ba354668c5)) (.fork (leaf 0x1d22a453889) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xe45c1380)) (leaf 0x1fe2fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 3 3 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(bitC h 54 1 3 (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 11 7 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(bitC h 39 0 4 (by decide)),(inc h 7 5 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 14 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ca40c4872686670d8452c433194c2159c17e432f876a2ae41db432b83860caa196ce7d095239fa195c4e5094213f2194cec10ab23b0a0e9ced103a63b4a193c7610ebe06a2192c899064909fe13f8a56864b225c0d44217842e0c7e41b8a5c862b11ec55c847c85fb298411e82fc860b065c10942f193760bc20d2c1a514b50bf62a3853485f70d7c52c42f983a6162a051c0a314ad0bde2988a6085eb074c1e4858a85e7294433b42f188661372176c47708fe02b425281aa85d729540cb81fc85d3065c24b42e793fa2782172c83311a90b8e46e8b0311b50b86508887f11a90b7e1058a54859f25944b381a8859b284453042cb8ace14b2164c56914ad0b1647282c4858f0e2c1c681a6834b069445f82c591d206b215dca570ace028414542b7827604f40d542b58142295a0d2ca5b1176069445f42a5870a0e040d342a387120e1c0d342a19de63c0a102c2051a750a261028d38850f081469b4285840a34d2140c2051a65076e0ed8c4e84fb076c626427983b6312a13ac1db189109ce0ed8c4683bf077c620427183be30fa136c1df187909ae0ef8c3a84af077c61c41e183c2308a12ac1e11841094e0f08c1e84a3078460e424f83c2306a126c00b182509260ff8bbc846f07fc5dd423583fe2ee2119c1ff176d08c60b58b9a83f307e45c5422f83f22e220fdc1fb16f908060fd8b7a83cf2db410081e716bd086e1008b5a842f293418f4059949a016201dca49007508466a788371aa1081669780011a6107f61038a5483ef015452c41f3811202020f4cb93172a026631f809914b5078660b81b31831077e61a8c37033329540cc8a5683bb30945508c2683b7310c0db8c44823b300c6008bd715322f62088c11117d9002e0058bfd17da05b400581ed03fe2ff408e8bad177a2f3c00581ff02d62ff408e8bff17ca2f9c5eb8bd917962eec1028baa82db2f0454b411d97da2e8c5488ba48017084408e81ff177e07b45d881fd174207e45c8816d03ba077c0f081e903b6002c7808eff1641002e0058b2e83b7076c59e41e983e62d1a0f0c1e916a9077e0f08b6483bb07745ba416d83ee2e0a08ec1ff03da05ac0fc81fb17a62f545e08bbd175a2ebc5d18b9d17162df408e81e703be2d745af8b59169a05b45a5411d96da04745b3421183fe07b40b58be917d62f5c5ec8203179e2ef45d7820597362e4c5458b9484072f645eb8bc1152908061008b49035e2d2a100c1df169907fe5d981b5176907b60b581fd173d05ae0ff820103da079c0ef8b6f16e22da45ae8b5f16b22d340b58b4a840307ec5bf41ff83f22e320fec1fd03f607dc5c041fd83f22e3a0fdcb7700062de20fccb8503622e1a0fbc1dd03da2dca0eec1e103ba2d8a0f0c1e903c22d4a0f4c1f303d22d120f9c1f303ee3bfc77e8b1e83ef002c59641f383b62cea0f6c1dd03ce2d820eec1e103ba2d420f0c1e903c22d0a0f4c1e903da3bf477d8b1c83db002c59541e983b62ce20f3c1dd03be2d3a0eec1e103ba2d020f0c1e103ce3bec77c8b1a83cf002c59441e183b62cda0efc1dd167e077c0f08ef71dea2c5a0f0c00b1649077e0ed8b3283bb07740ef8ef91dee2c620efc00b164d077659a81db949a2cc2005ca49164500260048acf001507660048acd0015074e0048acb0015070e0048ac9001506e60048ac10015001e0048ab7001500160028a7d000d06de0028a7b000d06d60028a79000d000e0028a77000d00060008a75000506ce0008a73000506c60008a71000506be0008a6f000506b65278a4b14d106ae5268a4914cd06a65258a4f14c9069e5248a4d14c506964238006834720fc00341a1907a001a0cfc80f00050676406800283371c2400341898e02001a0bfc6d1000505de367800282eb187c00341718c32001a0b7c617000d05b62e9800282d717440014169800e173c0024167800e17340024165800e171c0024163800e171400241618006170c000415f80061704000415d800616f4000415b800616e400041598b4a00220abc589001105562c3800882a31614004414f8afe00220a6c57d0011052e2bd8008828b13ec004412b89f20022093c4f5001104962798008824710bc004411f8856002208dc4290011044e21380088203109400440ff8846002207ec33b000903e619c800481eb0cdc00240f3866a0012076c3330009039e198800481c70cbc00240e1865a001206fc32b00090376194800481b70bf400040d985f6000206bc2f90001035617b800081a70bd400040bd85e6000205dc2f1000102e61768008816f0bac00440b585ca0022059c1b9000902c60db8004815f06d400240ad83660012055c1b1000902a60d78004814f06b400240a58356001204bc1a9000901fe0d3800480fb059c000407b817a001203cc0bb000901de05c800480eb02dc0024073816a0012037c0b3000901b6058800480d702bc0024069815a0012033c0ab0009019603f800080c701ec000406180de001202fc06d000901760358004807f01a4002403380ce0012018c065000900ae031800480530184002402780560002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x10c474e428983863aba143c287086e38e2143c1b91c8d0a1614284371c6d0a160dc8e4484f309e421b8e3284f306e4720427584ea09e41088d5a84f300146b4427588a635da136c26d04ea08446ac4275800a359a136c4531ae909ae135826d0422355a136c0051ac909ae2298d7284a3094413582111aa909ae0028d6284a3114c6b84205840a09441268d1e84a311546964233851208cc1268d1c84671154695422f850e08bc1268d1a845f1154694421b850a086c1268d1884371154693420b841609e40b68c2d04d9082e0e48c588403080413a826b04a230aa100c1c918ad07a6119820b03d208bc100821b08ad13ce2f8803914a1107e20f8a58881306c4050840882e706cc0e5819102e502060d88087010113b60d880c1014202021b3c1b306cd0f3625383cc881f103c53043df94ae062c1ef44e79422297450b82e914ad138653089fb12c2278220bc009082e164c2d9402980ba00a409b44df95d2249a0ddc1b7094e063410a818103750d361a68134817f06d405f44db8a6a298226cc52d14c1135e29b8a60892f125c52e44d38e5e294a1d8c3b114b5132e0008814899307642d54107820e294225ec8c114b50bfe00082fe897706cc0b943af875e296a1d9c3b314b50ed61da8a5a87730ee452d44b783620202085c10b14a1040e0818a50820b0414528410982122942016c1af005908361068a54896b127452e449b8936297224cc49914b912ce0db81ba8413082452a44b1800601c20f7c1ef14a507c60f88a52895f137c52f44ad89ba297a177c1b30db90a3e1478a5685230a4452b428d851a295a003c00705dd0a4e1498a5686bb0d7452c44ab89c2297a254c72b14a512563928a5289271cb452944918e4e294a1b1c36314b10d6e1ad8a58891f279c530448d93be2982245c9e914c112264f28a60878b278453042538a5e298211ac0090b6507ee25584b114d500e601c85f514a505b6129816d1816300c600823502da302c08e8c011806303435f8bed17e22f740fd8bc10cf108d60a18a5082db0f1411a8bed02da122c1e2848903f62f7c5e28233041607a4117820108ae086c5ab8a8116b1122e1e28a5117b22f7424481fa82db2f5c5ee816d03f512265e080c6890f37cc1ce8df483d707ac5294485867e0d140d3448386360c641708a5c819f033c06681a689031cf4162447394aa072c0c881fc860b10fc0d3402b80c200ac182446594be137c55d84dc88af115c5b54235846a2fd2194c3291d8d11861948ec4878b08d45fb41e983d22e5a105c20b174d0d861318aa304cd0b760c180b304c90b2e6f988eb1be9093668a81df1a2508de6748ccd198908c60cb849a841f0b1c29c4203841e29520ffc2cb14c107b60e084e283c3179c43041df85ba29520eec18707a5076e1e288eb14b505ae1b08a588223128c18a410f910e220c0d440d19b420dd46d1400b83ba11840ed81df03f230cc0f082370462002c0b581ed03fe304c6008c151782080c0878bc1180630045c98b9501a21a2c528410f97362ebc0888bc11802043c5d14111977a2eac5dd8bd117ca04445fc423184622f2c126811d17c108de126811d046e2f945fd800b182911860e48c5c83bb31c4637846118be0774630446183f230bc138827d04ab072462d41f984aa118411a8bfb03f208dc5f34461982208d45fa8bed181e300c54d8c00846b07e45f18be1040607ee0f38bc683f3079c1188bcc83cf08d4230846503f207ec22b81e688cb07a45cc446184162ea222bca5914aa2da402b8b6688ab34840038d22800b35740028d5e88a735ac1a38d6c886f38bc4a68e2c88633a641e78e9a86530ca476185491d810ca61948a60885f3b8c0ec8ee484933bac0048eec846f08c45e88249041607b45d64231846e10bc0f48230885f082c5d541e9972607a452880951729072662881c918a21c4c62941c994a6314c0e48a5e842329646a88d4f04220c7452e428b8516295a216c43305d910ae52a821900920b7a159ccd90566336a105cba301462e92103c22b0355025e52a8207012e082a0a9c153035510a673e84bd1cfd109e0cc80a30515109653089df1616279a14ac29514ad108e033806b04c1108603d807504c1106e2998a6088271ca45294411847208ec0d3440f93f2256c4f4440984760202203c4eb087a11da201c4a5094e06aa1fdc451089e069a1f6c86f10f206b21f4ca5b104a24bc44289f907c50d1e52f834714b10f8e45d8a5a87bf0a6414943dd853606aa1edce7d134a39fa1ebcaeb124d0f4e1308a8704c90f3e2768a5e879b060418a43bf868e13721dbc4df14bd0eb652d83c90a9e0c241d743ab8e761cdc53643a794aa296419b82df06b6081c06f83a3812e06aa1d0ca1114ba0bac52b402f805e0bca1cfc85303510ca67608ec3065227fc52d439d91e623bc0d64399954a08321cac32513bd0d7e1af8a5887033234651437f99b20a7c66d437d91be2b7446c437b94be11141ab43799186296a17ec43b05f90dde2618a6a86d31c3c1b3c6e30db90d6652f84d71586136a19ac33514bd0d5e26b8a5e83873aac0e18eac86a70b5409b434f835a207c461434d951e04c219dc9e315fa27a219ccdc51bb506e671d81b91c790cbe766832e866f0d7c52c41d383a63b5a197c1d31da9068e1978a5a834306840d1885e866b10cc26b418994a6)) (q (ReplayFast.packedGroup 6 0x3a8c0e145039d46140a21bcea3086d153e2df854e8a9b16fc2a6428588020a12143c4011c360a1a30fc5bf1ca518762df8e548613209c1848a5a8c37294409e8037021506560ca84ba8c3306ac201830708f107ae0f5803303e1185e52e8615832e0a4a309c37f19cd18460848a7f020d183e52f81cd06ad183666c82b119b5182e52d80930aae0eba304cc030d7e3002128c1e9054231d412843e3812602541f1410594a20414543810884cf023414d82668bb3155c2ec46079b1a36c4302cd951af23602301c5bf080239646c68d831b2a36c46e18dd71bd6380470a82851caa398c3008e5f1ca606e47088dfd1bce374c6e08dad1af21152300cea31cee176c2b88503086e17ce0e98501065e180a288c7e501262942005c2a10a2217cc63985d50c02002a2f9c20b0015175610e8c5e8b7f297c72484411c950a866128187184d07a60f485d514a217cc15045bb8b7616fc52d44019c3e3874200894314a1180e77082488c0307e40b6403594a600d427585ff830a07aa023c047005e00b22fecd8d1b2917ee1fe83ff14d5160610a85808287300c0a18c008bf30fdc1f94171925e05c2028c0510bef00d401645f58dc21242022c02f008a00b22f8c31905fd17ae07e83cb035517a629d85388bcb02c40d545b78b6e21a22f1c36b035517862b385388bbf027404145dd89ca29aa2d6ce770ae216b42edce851d0e0cb47358e708bb3024c2e44201990e08ac64441e798ea086a08ec1e7023a08022ebc0390bde040a2eac2a1007207a22e9cd811b2917466438735191100c6083803102050876643821d1911173e52986e70e6a124a2e6ce5f1ce10c2e52d882714920c2a153c08d054e0d822e5c25504f917260c2825e8b8f151c29c45c5830a11f20b8c82702e10cf61a1833d034d170e04f80be8b83012410445bf9a7a0c2469f45bd942215b452e44019c3a100470f45bb9a7a209c69f45ab894616aa2dcc6df05dd16de56988668b6b0bbc0d445b39bd63802041c083096d160e029858286370c6c17f4041808200ea0b7c49102de124a2d8ce631cea3a122d7c1db035516b622b843703a6140412a832f04f916ae2508a6a8b5332dc666434f8c7623120b8c86102e221a20d2ca5b034a0b1431d834e8b4f297c27583b68b4b152c12941ed89d607b22d1c28f154a0a422d0c1c106ad167e0e281a68b3b1c4438781a88b3705e40c984ba86cf1c3c1b3459994b62094286459792ba257c0d4458b9036132a2acc5590a8a12222c4c03300ba04222c3c1a7082205ca2c2c9a1134606b204cc09914a10e6652a839905bd0c1621e830485a30b4416b8a6a8b0700d406581bf005916060c081f08aff091c12281a68afb064425d444b889a112c0d3457b842a08640d5457981260ec224ec49d14b915de0e6802c880310044a08a5a86930d241a581a68aeb024c52d457392c2258c0d4450d94b624bc1f144ff94a2042c544810489fb023c08344fb9cb639ba13cce4f1c4609e227ccdf91c1913de6e78de889eb373c6f144f19b4e36f222acd7d1b210a066be8d9684230a04108445399be33ca218ccb31991095e6598cce84a3095c65141c9839231fa126cc6518fd086e6328c78800b001422a8da8800b00142298d92800b001410d8251049a3512002c0051afd086e218821b09fe342a218c42f09fa33d2217c36909f633821b4c27309f2332a139c27309ee32d2139c25709ea329212bc1f304e6323a038c01b003a000c15b804b026a0d4403841f38392095c63d41b18362004c15181f28393093c0e48c6685e30bc452f43298366258c3af836883b31fc40ec893d1372281c520404189e20102188c57306210c8e2d08322861b167c186403d8b3e00f20f3c1e70a1908060f38bf1040210c4604424f83ce093c2178bf28387070c19445038386140a22bc4570a0515c673d8e8a8adf39e474545699cf63a222a9ce791d11153e72b8e688a9b395c73345499c320a1a2a1cdf11c0d14de6f78e068a6b37c470245339bde3812298cdc51bb914be6ce8db28a5b367c6da452984ea3622102ccff0409149668082048a373354675451999ae33b228bccab197d002e0058c9a8a23002c64c450d97e2093a0f3c50d03ce2f22286cbc517bd092676d824884fb3b6412442719db63b7a12aced91dbd05b60b68c82841705b4640400b82da002c64241f9841631a20b6c50d04aa09f4138816d03f230c2286c20b18d914261058c6a84933b7412441d39d9e074a194cebf0651140e75e832888c33aec23045019d7211820e1ce970385115e74a81c2886f3a4422b42899d1e0a22143ce2b050d0a1671482848373389c0dc84371c6906e60dc8e4288ab363c229c0051af509d66a5827484db3524136426b9a8e09aa108cd4304a100161268453000a35041088d52800b00146b0445388a635ba102cd11040908ce6878232845f343411742819a12086a126c4ff05021154683824d1a2d115622a8d2489ff33c427eccdd09f7331c27cccb109ef328427acc8b04e731dc12bc1c918c5093e6038200839310c40e4827304ae30a4602824e8393072462a443197de10be5e28bda83d32d640f442a196ae07a2124c2a1049210bc774424984923bc2150c2a1086210bc773443184923bba0e1c1c31d5210c475041c383863aca22bc4571d4e10c474f445783863ac2144c2891d4a) (q (ReplayFast.packedGroup 6 0x61437346e98876151c2e246e7857a099a0f9c6e517da050c0f945bf83521774265417382fa05ca14ac3dd0529093e372824f0b7d1b965e080c688c332e466684608dbf15b46cc45b18d4616c22e2c4eb0b891b760c286b28c131d243a581a8849f093c08e860917d90de652d892f06f11b6e0e581cd058d1b6620784aa8daf06ac18382ec8dab08bc6718cf68da71a4c72f46b582f611da117c6b5045d084635a821084671ad411945258d6a1492102c6b50409001635a800489ff294401b84fe8da3297c22284ac8d9f297c21986cd89d612b2365c197093d1b261a083588d8f366c30342e794c2221417346c594c228dc448848c8bc7060c253847c8b97155c12f44418882297a27dcc870e7a3222230c37f19c50a2635a8e6b14ba095c6718cf7045e36046ca8dab1b82374c6f38dfd0d2609d473a85710862114c108845509e213d413c8e611ce23a1c21b81c303a6172c197846105123a0474183db1cb213ea2e1cda11b4603442f1451593f218b21bdca5f0cb62aac1bd40d981b22952283c75f0cc9134e2698ad3092506860d088de824f02b423f40db811a170a06cca570a42036c06c80d7070e296c000852b0a0e1454093433394ba065c24b41278956297c33b86650d0e0c9c5288a5905d20154508896706660d6c1ab8659024e107420a81c114a613a438786c303ba0bbc0cc828e8d870a7414b8a6a8d83027c34c46bf94b20d8c542816a8d7b36841f68da28d77296402a835a8d73298444d848c8d6f156c2a2848e8d6b341415f8d0282db05b463a8c7c8b6b15cc2da40b584be02d41304449847211240ca46b381260af412f86b1955e0972076c92f126e197c07683b085d329742b382e88b4b298415185a48cb71114255461d8fa2242a028c1c700a106c633581b085fb0bf453045f794b2015420c835a8123235458388d680eb06ac1ee809100df01bc03a8697017d17d640c810f099516ee44b82e48a9f0b2c6fe45198c4606aa200c51919a233120d7c5f714a606bc01681a9007217d2143c4010a9d09ae143854e845f08bc13541f983f232520b6c16d192d153e30e854e84eb187473241b9837237e4709426d84da16ec13a8d8a8c3f09b46c3456d84da36120dcc1b90c3d0a1670b8284858715b452b42bf857e294c16187f314a10e9e32d83a68d3f005434f46af94a204f433581088a53057c2944659910a19622bcca5b0aae15e2313c5670c4d185e52b8a110b7a185a2c0c58114a5014606180508b43168452f459b837a166a118ca5d0ace08c20d8c00d03611a9619f86a4837f013c0df4651913a1942126c2a1049913f627e8a508d5b284424546ab93fa1222354c4470892069a353c74d0789196651b86588d4b111c2f846a39c2a0a12350c05300591a7e22585f08cf31b9417743f388320fca063c0c70cf22942099c133150604d22a6c4010a9906fe06181bf0bed1a761ed8a5c8d3713e43458a6a8d1f1a3c1658a5a80af015c52a469982662a1409b469780ce01ac13146959bfa1a4e30f8e110371168e010801914ae0f7404f85a280ef168c52b407580ea01ec131406f80de01dc1314691990e32242e884808b87008400f801907ba170a347cdf3079637d20a3cc03028e3002346c30909951a2e6d083731b4513e66d18da106de29621b9c37314b109e627c82788d133984300468190b2368a1cfc855073d19fe52e84a7031e126a308c61114a119f607a81aa84cb097c03982648bd737cc2f58df48cf7333467145bf94a22f642df45b1886e18742d841f5806e08640fa4675924e2b922e1c2b70b850f7614c83dc8ce7125c071849a8bbb223c44981a8885b155c183842c83f704fc0a081fb056d103e27485dc86ef2844207431f9cfa39fc2148376863b0c7418f4671899e0b7a315c2cf0c5519be47582f88cd7030406181a68cd318747314575925e15d432f466781260fa2332c6870d0a06a2331ca5b060e0ee2286c093012a1432097c12d152604ba330c0a311a9197e49b892f07690ee652d83b915120eca32ec055066d192652a86490cb7296452a804d06be018416f409980960d3204ac095013119663a689fd13d5195e02581348cab20cc265465393f627aa28ec51d0a4605f452b817314a919464b0858a8c8f20cc323428f94ae0a4c547828e806700cc319464f94aa083454182028c9b05e4325c2bd04bd192602a83a68b17214c2c54647906a125a322c7130959190e161825e8c83188c15b463f823e049c535463d906620d425a463b8d0e1a141cf463783520b3c4198853099518d633b86890b1118ce33b86890c52042a318c2d503f918be52c816b150a0d8a316c95b0c5728444f546298cee04f45284069826201a4096462794c216f444884888c4b1394271462384be02ac1314621827e0504535405780ae296218ec31d14b116fe0a1824e8b5b152c1d843d1926e107c1e889268a931f4457545298ae6162a284cea30b591006200854884f316fc200827885133a8c14441b9880206e2150c2a10a1108462dd821084d716ec135426d8b7609b2105c5bb0a5107e6150820a83d30a840fc41c983d20a840e4416d854205b21b4c2a103d20da2002c1e9054216ec0028dbc885f07a4150842f19e507ce15081e903e5093e15081e9049d047615081e9023909ce15081e904e6333a28bc00b0a2d115e75184568387) (ReplayFast.packedGroup 6 0x1a0c02a83df0e261c3c063868506ae1e8416a8a568f4b294433b47a3859e1952217c097085d1e8644280970f361e7e497879d873e1ce23cdc659085d1bde0c183d3016611f2379c6590ded1bc60e5824103261bca32cc0dd01ce0d921efc3f5125e19dc52880c70d0601544428a3714ae0b5436083df068e02f41a28927083e04bc098879701420adc0c1858687bf1a0c02a8a5705aa19dc5288795047a1a1434380c70de2151c1ef85670b7a297416786590ac61e6a1efca5705aa08f42e383df01a60adc34c80a108111b0609d86c08f3719dc52880c7056e06ac1a686990006107c05182e50b7619923ccc9b709551e4e3c98a5c8f2f0374073835c8f270634253849a8ac70a642b146f18a421a0c33b8a510a46295c3b6850f0b461474242805505aa0f7c34280c7110a24bc3ca82b7035604c41a98003083e1ce4051839f05ca1e4c0e6850085cb1a143438885059e284417282e30a0e0b142dcc6f10b711e5606e80e70d7d1e4e174876d0176069a3c8c71306ad102630785f906ad0fd61fa8a510ced033e0e681cb034e033c20445f98396069a2b1c18307a50fd61a0859508760fd436d835687eb151c21d859506820d5c255860f039613a427280c50d0610643bf80550bf20fd42fb80bb01ba0c2c0d3830f04860c8c29c82170aba158c2be478f89122c541e2478d95ce1f423c5cce3046507ce5288bd903e51e266d785308f0f209443045ff8876169a2aacaeb0fa106d62e181b50d790a9e2e182a70d35132615e85fe8493155426441d383a609223c2c2b7026d1e0e508865912ce259433244d9847e1d3426c47818ab627f426b477f818a0fca385ca370e151df612384ec869f23a41a7477b8b2e162c0d44779819e0fca3abc1b707d918e631c875682f307140bc44bd9b0635e425e427d8d0e1a143328597103a195212ac25504f9048e0918a6a8eef047410d47759b5e1c523aecddf09e907fe16381fe8e8f1bbc6e486028e17112428388531066110a381cd790b861d1a2feccaf196e095c3a245f59bda3802292c5fd0e7912f6140871b1b1a11521b4c1b30cc9084665783690dde1c0c10841b984f206e43ae4379925e0de415dcadb09790ace04f812e8553295c16a82ba8363336466d82b30551004e0098015036109c642981610be909b6292826c841714941054205840a082a0e9c1d304e109560e982548a631c2c29847738e16376238ac70b1bad07e60fc871482db05b438a423399fa08ca386cc930e191d663ac8a608e3f1c7c53046c994b2107c02a835e8cb7196c52f469f8d92297a294c0110d3d10b6010801d0859110e0ae8528848b110c12246ff80f61bfa230c46114ad16c66f585b08ee312fc26082b68afb18842be8a6a813304f404c476f8486021c12f476d810e13b23b5c54704a515c67008ddf1bd5131e6fe869304ea39d430085711cbe131c72c47699af21c223b3c31305fd10be15b813088130284096408b81161022042c09b010908462178210898b131473e47258a9a380439247659c0237543518de704d637f42a986930e66131e1ed875b1d0a3adc26347639bbe379a3aec2750d111d6e19384488eb3151415184d68b93151c2e4475791d212f20f7c1f114fe07ba38dcdad0e351d560ef87d08ea70adc09947479b021d1a002ca5518ea0874002475188fe2a7c23c445388a60842122c1bd04891d3e16a812c8e6709d473a44538e66114a3a3cd950e7915462a884a308f11d1652b837f19c51d0e291850504bd1d0667d82328cfb018433e473f99221c3239ecdab0e351cee1208243034d1ce620f83e507ad13162628e7e8e6f098454e826287030e0465c44b3831612ca399c38108611cc66c18d948e5f10c4377472d9bce1cae6d5871b1ba51ca66d0836b1b4508be67b822e84d301ac1344727870232e46664085810a12da392c6a30aa619a42f9ce751d0a131e21b85f2898b131426381aa8afb0b4c0984245848a15f2391c62106a51c86310869889930fe4264471f8abe14fc26d470988aa13c2353ca6113fa1a9a37bc2b706991bd604f81aa8de705f425d4515990e089c644444990fe14520bcc17908911b962de856709150ab666c82ad19b517a60da81ac831f063c25945418abe17a2280c02f0e110cbe280832e8a77298429d855f09b5016629d854114d5015e02b805885131bdc37a82888d131bdc34445098dee1422300c6f70c01180e37b86f50c05094637986e504a113c637a84f08a631bd429843398dea0ce20e4c6e503910da637286f306d110be37286f3085d0476372811c87031bcc1c042738de61b9413945178de6145a005c6f3001632ac66041d38dee074a197c6f7065d1c6e37a8dc08e2b1bcc654470d8de6329a385c6f51b851c26021802c89af298426b8ab304a51c1e0bd84ba8e0b06142a38476800b1bcc37a86e51b1a00122f9c6f70a0617ca381c37f19850aa61548a6a8e0305f42e546ff81fa02cc0d546fd80f2017c33e46fb88d611bc1d846f9830a172a37bc6f714ba3b2450e8eca8def3b241618eca8deb36dc44a8db88cbb334c11b42b18cba2962156c2b1055a06aa2bec17b0af91bce64e823f193d184e52b8cc519a2184a11fc23f14ad11ee23f8aa308f5017602e81aa8da737f436945b19c0216c22cfc6691ce9071e0e3859e8ddf114c10846eb995e0dfc65b867a8dcf)))) (q (q (ReplayFast.packedGroup 6 0x35611181aa817703ac05d8065062228ec072843f088229845088425047e21fc245855b0d4e035452b85630d06015433584c30de503ae528867681cb02ec2198a5c81bb238c16285ed075502ee05d8a510ced02ee1888a5700ca298443f83090d06015416a80bb142224bc06e82d500aa106418780cf035a05c206ec795098604bc187835b0562028c0508217063a046c0d684ad11b211b44748587018600b41a680ef01d603941a840bb8d0601541888a3b14ae0194530887f14ba03740cb83910e9a27f406384890c4e139c3c9849b01760adc22d84a306a50e46032839105aa01546bc846100ca29841c88a3b0596377c2ad89f91cb23a341578c5f094233bc1684461855e317c2308e8d14c221fc4978a3b0596377c39c86870d0a214c3cf8327078a258c72c8cef05a11186097830f094202842348460898724bc51d8a610e721a1c3428853059e0c9c21244b394c21d3435544a3875212b2250c0dd14ba0b5402a812f061e0ac4050809f042e00ac0d5879304f6158a168cbed023a0a840b68caf1976079c65b8cd3046e1d042b6800b080208146c68d990a5a382452e832d1cda050c16a8eb50cee031c5ec86c104a217f41178d810c0e365429885330a9a154c22b81d3065e10dc7428e750cd21a8c7008deb0ee60b4439e8159094e170a1c8ca5d032e0b5402a858f0b26031420c834d0f360c3c0a083910f25118610b84ac843f087c535440b8d261cb46fe43df9b021b1c6cd87150a5a37ac29885430e490ea605082168737070436743918ac2033c2be822104250e3e3b985b086ef298443f837681bb03cc06e815886230c4452886768623295c0328a6110fe0c243418311088210cc52e8a110d8a1d7c3b0839f0caa141a188c92f00ca298443f830904860784255845b09ca13a41888a11071e25944b38664871f1b143af8761064e0e7c32a431186ae072c02a8a5d02b2065c05d849b081219ac2b0856b01421c8a0f0c85503c10c2e53586c30572098a16bc56b05ae105a0acca5d032e126208dc1590752046c188830a82e3015432c87a702e10dce3aa812c864703c431143218a3a1212187c0bb06b50c3616a82ea8577195418e82e8855f070436642ab8e260d62121c3cf095506960d282c50575085e0e685f8835b0f3c25640658cee031c3418a5100aa01941a0887b068e24bc1eb841f0f2e1e9405e854708760f7c10b8065035a29443d28345017a142c121876d14ad090e21d81a702e6295a10bc2f707360c2c1868391071e018c3a941ad80ca0d041a3887b125e0f5c20f87a50a8e10ec341805507be094c52b817305aa1214031812c80cb019433b41a1833207f20c4c4a109461d5a073c7dd0c85034e73e8e7f0852130c3ab406594a201942ca887b0d0601543ca80e701a60e6c285851f06160c341c8838f0182018c3a940e78876068425680e7031201541ad80bb14a207340e581a70eda295a0d0c43b07be151c341806501ce062417b858d0b2213940638a5100aa295c1a6855f0c41062611e8a5682eb1cbc3014145855e0aac0d540e78d0601942ca887b0f2a36346778bed023a0a840b6800b17b229440a181c906e632f42008d79040a24bc704858d147616441658ddf0a8e10ec02a83df1d6e107c20a873910a621540638e8d0cca06cc07380650d06031c20a8a510b1a16442a3843b00aa0f7c26784e5028a08f452b414585ee05142af8a56828b103c3ab82d314ae0a0c0fe40e7895a07340e08c5f04a232e466982370e8215b46cc852d01ce08f452b40e785ee0b24205816b01ce159c52b40e794ba39ac0a28129022e295c3b6855f0d82039c0d38da3198a0c0c6d784611b9214c411787150a6636046f58d951c021cf43518dd304d6379c263414594a2031c02a8a570abe0d4c3ab813d056e04ac0a283dd030612ca032c43b03da151c1ef830910f624bc03287e50bde085c069839b0c720d6420484ab0e26090c1e781890826136c42f817505920fb416281ad0d92068210bc5ef0fca24bc43d843b03da151c02a83df0612094c12184ab079e0d64204885f0e2602ec18181890f5205aa032c87b0d0610ec2a3805507be29443d580d307360194069805508321964185859b06420d6a032c79506160c3c186832307220e3c121806500c6136c10b843b083a105425584e909ca1d5c29d8a56842f0d6c0978135042e0b6c16981410aba103c32d47ab8876151c1ef84d714ad1ea631c83ec8eaf188453582d30d311d4e52b807706a604f41ee459b888a0e3420442418482166a1b9c1e70baa1cfa1b7c05506e60dbc2be45d79d1a10da2bbc18d093514fe2c68ac70b22015439c886910c20bec1b984f306de15f429f855d05ee09041218577034d1496111820887570eac209403b89e600ea205c31d017602440d380a307eb090c040435194a2041c2eb82b70eae217a188c4050622102a0b8c87b018a2464487817111be024416280a3036e1d4a190c217061a0c82168c3511b421492037c08d00dd039e073837306ea0f7453582d103560ae41fa47a7863a0d6a0f2c2bd03ca097a3d2c241048612123d0c31d02d50a2e52b8567032e0a2a365c5670d95185652b85670c2919ee65b867b045d079e12681e70e190fd610f800687bf10ec3d283f5146e221434183df0e26015406387a1068e24bc493841f0f2e10bc16a8a568f43) (ReplayFast.packedGroup 6 0x66e06f835a821f0c5c24f40d184de098a061c43b01861c4c388870f055619142c8858d079e117c2358825125e043c0dc819b0d06015406386850cca03443cf839f0ae6165c000835b10d21e1c52e84f3062e0ac4016836f06ea15740a2866f0de214fc1518378833710ec061870f0e220aac0cd86830c8a11c423583cf00aa043c49788250b1a164406386850cca1e7c1cf85730b2e00041ad82b110d2297418b837506de14fc0a2851f07a506e6528867683370154061870f0e220aac08780d18d0a06e2061c0c30fba034402a8549033606843428687087607842cb84ad08be08c452b41e18d0a0d9c08781b987b619920cdc0d1087616442c686850d0e066c2cb82fa8337034406187dd0b1a164450486ed087620944da8985038205bc4978825141221ec1a7858505f503461ac843b0d0e1a1406885970956117c1188a5681a3030c3ee86ed08761e640f68493141220944c2819b125e2bac0e581cd02de151c43d828b034a131c2d240c38186034434286870b2e10ec2c6859105f5030e1ac80d1018625844b1866481871a0c032843b039a034406186850d0e12ac2cb828908be1cec52e83ab0632144c25a40d1936a0cc42c8858d01a210ec575842481a30cc402a80d108920cc4068858d0b221a0c2a3843b0372147c3f28a5100aa031c25684e508e20f4c52b829d03c21b0a0dcc54708761a0c19880d103720bdc3f28a510b1a164402a80c7095a139423883d3029e188452b826f06a511262a486850d0e06841b38665021e0f6a212c44905f50f6e497839f0b161ce418e835a8343077c0d041e18c4210541a641b9847a295a068c3310b2a2bac068867714a21a0c0e681cb1bbe0b2c6778bed023a070462f81e717b2050c12885fd045e21ec65782a102da32ec65b8cd3046e1d0430f8d8d1b32181c28b840104da14b42988533125e1a142a481df018e3a3475b8e090b1a164402a8d791b0236540dc82a30a12372420a87390f3e1c5437183671bd6124424981991c021a0410486a30e7a08b41358dd30362379c6fe869304ea1a2413c84f509e211543778431198906e603280d1037210ec341867714a215240ef80c7038201542a38a570ac61db4360821700020bfc189866503561b8c1b38493033208ac10441b9847a295a068c3310d0633bc5f6811d0382317c0f387e517b229440a182510bfa08bc2ca8caf054205b465d8cb719a608dc3a0861f1b1a36643038517080209b429685310596377c2998eb7084a3a340e581cd1c12151c5758d791b0236540f0850b0546372438a8deb1c021a8c1358a57198a168c1bf843101a21bbc6e984550ac6170c6f384f11bfa06e20f0c5951b1a33bc5f6811d0382317c0f387e517b229440a182510bfa08bc6bc8d811b2a209449781e1195e0a840b68cbb196e334c11b87410c3e36643038517080209b429685310596377c2998425057e3a34704858d0b22151c21d8aeb05ee119c1ed8a57198a0dfc2b185670abe1db42188e6b054e085c06886ef00021dcc22a8deb09e21d92233c43b0b1a164417d41b989ea06e2212c23d14ad0cc62a3843b15d6128c44284db110a27e42a3843b15d60afc3f28a510a1a27e44f582c90a8e10ec198853901b2085c3b7844908ce1092286c4e308e22094286833104bd136e145835889470d6434184a3098e0a22145c9f913d60b243e8833103be14e406c8217056a11241458a5c866308f452b428988760b2c0e681cb0b4a37246ef8caf17da0474150816d197607b462f81e7196e334c11b8cef0e8219dc5ec8a51028609442fe822f0c3e145c200826d1c1236346cc852d0c0e14c438a85331bd63804351826b095635e421d82cb1bbe151c26d867714a232bc274847107a63a340a78a57198a0dfc1988565052e1a6c1444509825a0d6c03180d7042d131e11e8a5689470d64061c54708761b6c26b8a56805b030c01642a994ae0b5402a8a5d04620ba430a819705160c6418b806b01660aa425144c383161492251c217035608ac1094291867214ca04eca57047a157c14e829080ef027403b433394ae2974530833309ce1b9424487610ae50bee52b82d5047a015452e82e906320c5c0cb82a90c2a085c1ee8213005608a417d84150d8512860e0857b04250e3e02881a683cb32bc6c68d990a5a35e46c0860707be36542988dc90a66024c2a681e50aa6317c22b825103a610c419780d1071d11b618b82b681a31cf425e872901a20ab437742739af207a40b6800b023a079c65e8401040a14bc19c85330a9a3adc53082511972334c11b87410ada36646d787151bd6380435186690a12397c3498dfd1bce374c39e8d951b0208bc52b8745047a1c7c1398515081d0eae5308529075511a616a847288c3159420e8234884b08c452b4417868e24bc1eb413981d204e206ec8e701b90eae39d876a8723159420b42bb863a17da05dc8190576132a032c06501760d1c184839114c228dc3428687110a11042198a5d14221e8c28384248723019405d83470682298451b8885125e0f5c33b84df14a2107c52b835180aa0b54175812f01421212173ca610e9a28dc17340f781f603da188ca610e9a27f43c7406f87ba01bc0d5430f94221092175c23902e5088e04680be81ef03dc12e4171834e10440b9411b874203be16a8a5681d729740cb849a81cb085c0d3805305d5)) (q (ReplayFast.packedGroup 6 0x30c21d8065083e105420e887b124e031c34282af10a60e7c2ce81b30dc21f440ef80e3014602440c480650876151c04881cd042e1cec3b68a56831306b4249816f03c206bc162873b05c60aa2071c54700aa10ec1fa8137027e034c15b8767042e069c0d681ae81a7060c23b84790982103a042c0c7010a1a0c02a80c300ca05d40c440858d060b2c0718ddf083a105420f8889010a2fb408e82a102da002c6578cbb080233bc2a380d11c12050c02a80c31cb210ec5758065035a24bc4938e8d055e0d6425680c70cee1a144298c5f0b1a1484285851f09ca35e45ec859d03ce3adc1028251196e17f46698237046608bc2b680d3014606c4023802d09e6066c01084c503ba0c5c7358cc503c9077672c82cb1af20474150816d195e32ec62f81e7196e334c11b82510bfa08cc2b6800b080208146c68d990a5a08bc6c086c70a6214cc2a686bf01f20dac25a885f05c61a444538dc918ea083a0cdc19b057e0ae4248840f028a07720cdc6970356060c0cd41b181c62bac21d80c30d0603447048cef010a222474682af095a0d642c684e50cee2f64342879f0a423adc72c82cb1bbe35e45f6811d054205b46578cbb18be079c65b8cd3046e050c12885fd046615b40058401040a36346cc852d045e360436385310a6615340d9841d082a06c41518dc90c061bbc2188cc4841f0844301419b85ba11e2069cd7917da0474150816d195e32ec62f81e7196e334c11b814304a217f4119856d045e107420a81b1018e0b2c6ef85470eae034c0a584790306066c6e4839705f20a7452b419b9cb22fb408e82a102da002c65d8401040a36346cc852d1b021b1c29885330a9a015430183df0dde39ac2188cc306a611b436540e3818e0194061868300aa038c0ba818985120b5452b4155825e04cc1698141027a0adc0c1847708f20554207417583360ac2071c92f010a10ec0d6868317da0474150816d001632bc65d840119de151c0688e09028601540618e5915d6019420f8415083a377c165887b124e363406386770d0a3a341578359095a214c1cf8bd918be16342728d790b3a09440f381b1040a32e42fe8cd3046e08cc117856d1b023664363852d0a6214cc2a68175014604a40c48047005a13cc0718479030e12a4107831d11ba0b7c39a8480841f24bc57586830876034420f887b055e02140d6805500ca12b43428927073e030c7048cef0cee1a1c74683590b1a13946bc8175014604a40c4802d09e6151c6ef82cb018e2fb462f814317b2094420e8415036204740f385fd045e3634150816d195e32ec65c8cd3046e08cc2b68d991cb23604363800b0802081429685310a66153402380e308f2060c73e86bf041e1b0452b420f83560dac42f8a57198a0bec11e86cb05c639ac45181e50c563ada071c5471c12015422e80e3195e023421186c100da01ac2918cc301ee3adc21883bb0e8d038e05381ab01f2038c31740a78162029c10941898a8e02440d981a70e761db452b409185fe0c6c241809105920bdc11e8a5682eb107420a80c70eae027416a8a5682ab13040aa8151097e0adc11181aa810b05d40428683039a1c4c2a3805515d60ac41ad80c701ae037c28482170e76077c04380630fa204cc15f864082eb1a0c20e84150396073404282a31b922fb408e82a102da32bc65d81c118be079c65b8cd3046e050c575867717b209442fe823319de08bc30f800b080209b4032843b0596377c2a380d11c12030c72c8d8d1d1a031c6cc852d0c0e14c438a85331bd6153470086a30cd205d42c684cf0a42147c23d8eb70dee180c3008e5f0d2637f46f38dd3031204a4031821701ae1afc09581b10dde10c466186c10e05062620e841501a606242b4820e82eb030c72c80d11c1210ec34181cd03960b2c6ef8cef17da04740e08c5f03ce050c575867717b209442fe822f054205b46578cbb196e334c11b82330c3e36346cc860700161004136852d0a6214cc2a68e8d083a105404282a31b9212ac27284e90362098c031821701b23adc662817484c710ec34184ab09d2107420a84e5018e1d5c04e82d514ad083e73585f2829711740aa83d2810b021421d80650a8e030c10784cf08ee11ec0568683018e0ac407c82b700aa0d3452b40858d06105420f843b00ca151c061820f099e11dc23d80ad0b1a1644575867710f603444978927018e1a141cf8263083e10ec2a380a30516045c05180c7082a107c032843b039a1c4c2a3831d06361afc189873b010a03e409582b9035616ac535800314ba052c17282f686271afc17f80f9042e021404381ab007e042a145c0910592295c17d823d05c20bda131c28b0d32098c25c82b685170b5452b420f818e1a0c032820f056201541ad80df01860a2416a8a56810b072c0e682170e7619ac04242898a8e10ec09882b7030611e405880a70411083e061806508761a0c2a3841f082a107406384ab09ca13a410782630146295c17d823d09ae1db4170831b042d098e2a3843b07ea1a643ab821705fe0c4c15b8183098211e2107c2d514ad03462ca83590876165457580d1122a1a1434386db0a8e295c11e84d70bc21e043158a5c83c3173c16f40d18b2a03441ac40f1869a15042b2862081a31a0c2a384190b2a015421d81cd03961b6c3bf8a57018a0b541a6823d025e03a407880d1041d06e602a87550261) (q (ReplayFast.packedGroup 6 0xf740c7415983261c1a0aac3f70efd0526123876c80ef295c20883dd00ed049e050874e823707bc5294115810e0212085c3070af5041e21984030b8903c6182817081bb297c21984ae81ab321c6448a550402035206bca510cd6035c44883d081af01541a68a5681a3298450886c4819f1324529403594a60af401a40bb843201341cc40a7880616ac02482d3029204c202cc7190e2e2182004c00906820d14341867714a20154053843b14c2221452b841705aa107c02c8304814f00241a086830cee294443d8417083e0d4452b4059814204ba020c56705ed0026575800914c2010402c844110fe1a9a02cc00914c20104575805910fe0c42032ca5d00d204c409e82b700c7100c18b84b480b3016433b8a5080b3031c52e8041001229845758a57032e21fc25985bd09ce1e4c33983190d06015415b83530142085c08d40418012298457586850d0e0164220843314ba0104193883304e1016634386850012298457580a700122bac02c8cef14ba031c341805514ae0b2c33b8a5105aa1b046ef8d7900ca396405d80630d0600245758e8d055e317c16840bb869a0264061813f0282100c0c1879308f615442b5840e814f0b3c0208327106609c202cc6870d0a298444289f90ae601641998327063a09c202cca6113f20162048c4e90b1e0b041244063801229845758065018e018c220843d08662b0c52e8a570d06015420c82d500d204b4067887f06ee2844050848b060a156c02381750356060c0538474810b06143254063818e0024530868300aa106452b82d5025a028c03182bb121e0b82031c41900aa0b5409680a100d20d341758a5d00c60c64072406394ba05641b2805f080501662b983c480832984167830e80130bcc003c009047e001c341805500821d3452b82d501221d2c3a487dd08762bac03281ad03b20164444839f125e249c06387c50d0e199420f89490d82206405d80630186067c0db818b014e128411880dd0ef60de42a2812680b3295c16a874b0e92015421d8085073e21ec497805914ae08fc21d8595018a10643bf862509b20fe40784059924e031c20f834d018604fc0a0818b014e084c1188221015209f402c40918876165406284190c4a138c29d834d09d20e44310405980b211e2020c0d10d06295c43d8091000e10ec0d6892f1bbe002411f85470ac60bac16a8cef00aa2bac06386850f8a1ee4061841f124e0abc1cf804102ee372424882a309e600b2068c43b0012001c341809114ae0d642c8887b0b1a377c11f85470ac60b54677805515d6031c34282af095a139406184150f3e01043af8dc905ee024c2af830a818704c40ba82b6813b05f41e94091800e165434f408594ae16442b284d8800f0024575892f000e222436d868300aa02143a4874b14ae0e7c16a8927018e107c284408595d6001c36d81cb039a1a0c02a82a31b92377c4448cef038200242a3804106b6035c335850905aa295a020cc5f03d205b43418bed023a079c65e8caf196e334c11b800b08021d0413681431b1a0b2c704892f047e107c49380c70cee3a344298bd90a0e295c66282511d6e0b541bf85630dd610c4360822f0dde170c30f8d83097a14bc36387731ba60ce429a8deb1bce38046fe86a30d2609ac13a868904f21da427a4007925e0024575868300aa001c3a4874b14ae0e7c16a887b00820024003874d047e10ec2ca854704a5010649380c70cca107c09680010751001e004868300aa08fc21d80650a8e001c21d8547047e107c0638a5705aa1db42b182170ece0104048400782ea0ac452b82d50eda158c0978217056e027c00081ab0a0e0db4030837105ee094c2b2855f04de16341858a6b150e001a020c2b701461a62004c09d018e0024444868300aa0104042870f05561a143cf8175085e0b5452b4085808202143ee868300aa2bac0618041087606b44978009111202143ee80d100aa2bac20f89270d0a0abc429839f0fa206bc0d986e103be0a8c0b7849103c2216c0d240c386e606e408a8154813b294433b406380aa05d2020c547020e02145758685125e002444480d10d061c4c3ee855503be0154284841f124e0e7c370841d082a0b2c33b8143018610ec0328041027e045c03181df081e0272031c4ab08fe1634085404183be0154284841d082a36340e681cb1bbe0a8c5f6869900c6085c06b80d9008205aa085c4b9097e1882083c08500121a0c38987dd0aaa077c02a8509083a030c21d8065031202145758685125e002444480d10d061c4c3ee855503be01540e681cb0a12107c493839f0dc2107420a8d8d0596377c151867702862fb406180650d32018c10b80d701b205ac020ce8d1b922f640e081cd1c12396421d81b1095611dc2c6825b04b2041c085840509e600fc020840c8363070462f8cef0e260f3c26784910d0231d4139419b856e06ac04d869882ab04ec1d34127814e11e4054807f0425038e09384768013031c071843b01861a0c2a381550146002402a806502ea066c08a82b70306029c23c419b81c61a0c02a813105aa295a0c4c13f0282034c15b40098a8e021457581d90fba1a0c02a80c3087601940e087130aaa06e40ef813f028221ec1ad8175063a0adc0db818301a611dc0048591046a0f3c16480dd11b1055602a8065025e0b6c0ba815481c71a0c2a3808515d624bc3ee80d100aa) (ReplayFast.packedGroup 6 0x4c413f864e80d71bfc23c847d060e133c0d580af0291004e18488190771001e0258a5314aa19dc52880331122148428285231476001c3878013027603bc03d806b0cbe1a0c06386850f3a04ca009ca55006622442828523147606e40258a53000e1c4c52a88911476004c0ec812905aa295a094c3a10361004e34285050066148c05a851d0096294c003870f0e221c4c4da8a550cee294444885210a1e16342c88ac7147616741cf80010ca219ac06b868303ba0754094811907a21ce43cf8013076a042407681a702ae03fc01c802f14d612540d5822d029107760b98066837309840d881b883b3015452c41d581ae143c2918ac703a30c7452c835b090a004c13f864682e70f4439c80ed05be025c31a81aa80cf194418e80010cd604c4217802300ce29740fd849c81af015452c40078096294c4da8a550cee2944282850f0a4616342c88ac71476124401c85e7000e1d343b0832714ae00040b985630cd6035c34140078cee294401988910a0a148c51d878d0a92031c0ef8007027603bc035869914b1001e2a481df1476031c3c6804b14aa19dc01988910a42141428785230b1a1644563851d03a2077c3428a53136a12442f38a510072124c0038a5501ae02bc05281f70411001e34285b514ae06640ef8a510efa0a6400341d184c2185c0d840ef84c203bc0d840d78ca20c74429800114a2019c52e849d03f6042406b8a5880cf206c0b08072800f295452c8485000e015407a82070411010e52881a7005e010c357806708f9010e0178043099e133401641b994ae0b5430b40ef94aa03bc30b41b18e9a194a0d7c3070772038407e84b5034a11fc26680f4822f0b5436040338306296408b86770a4614845288a570eda1414019851d090a03d2019c5230a1e00cc290867714a2295c3b680c70327295c52a81890b46085c0d384850a0206aa0b7c02f0c65056603f80a9041104b652c8055025a031a08bc04b14a629540048a588157002452c40338096294c0198a5900122952019c303022e275400b8001002a012c52985210a0a148c5638a3b14b212143b38033158e005400b8a59090a148418d811713aa273400088910a0a143c29187c10cee29441dc867714a229540ef868300aa031c33282ef0332295c14982090d8202aa019c6850cca167417787d114aa066452b82bf0fba144402a82d50c4601d401982088157109c055867d0d92235208bc303000222442908a3b0a0e27ac5088a5d0d4a2962032c30308ed012e03285050a46056403281170dd22b1c275870501e6012c28285230cee294437b808d0356021c0e3816f030a13ac15e81f514a905be528867682b30214528867680c301841d14149814a193a07ac795077203d407086be822f019402585210a0a148c33b8a51022e019433b8a510096141429180930c9a296405380130142295a08bc3e9012a193452c8a570292029a047c347095901960328a588103023c308406580ca2952039c8910c6d019e1fe85aa80cb01942ca8ac71122045c56385950a46012c033808100ca19dc0398a5d038205640538070822f296c20b82ae80e722440e0830909d61a0c03984eb038206cc44883bf0d0e1a143d1866480e719ac1df83d7126e24bc52d830700e6045c05340738cd6015403941178112004c08b861080cb0204033804b083e252c02a879702de019427581c100ce0c2456381b303262594332419391220efc32a866482df19ac03940a7890a0e3a039c07305aa295a039c1c1085d0196033841f129601543cb8ac70a1e148404085230b1a164452e80550382031c3c98065055e056415b8485026601cc13f857b0356126c01b84b106da029a041c1c102dd0206528867680cf019c0c9806714b2020c0404193925e296a041c9370a42141449a892f14a20ec40448320810329640338081126e012c2908505125e0ec4044851d071d020649a8a5080cf224403340738136020a033ca5900961414563867714a2019c0288081034e064c33b8a5114b2019c028804b0102069c0d986650d0a1a1c3a68a3b00e616541cf8443119e0f5a0c9c4eb0d69020633b8a51018e148429182b50101019e2ca86830cee29440638a590a4214142918ac714760d1c26683d70e72019c52c834500960ad40d3851c80cf019c34286870e9a06cc33286b50886233c0394067890a004c25b808314b602544fe87830b32297403386290cad01ce4fd857313d501c615a801280cf13ac176404b8a4214145638a3b032601cc0d7874d14b6005c00a8a59090a17c417f876714ba019c0d284070ea202b40d586290cee031c3418a5109fe00dc0e881d5009610ac106827f00e106964fd81a480cf005400b84850be2297450888910636296c03381b1079601e446f837d083e031c0998a5483630ee45288676835f064c1818a5a834b224431640738326296c039809314a219da039c1930a4214142918ac70e6e01cc39b8a5b060206bc0d2407380e6005c00a8a59090a1d9c0d240bb94aa070405d41af8536295a0d2c677018e294415e86230c3606aa0c9ca59032602f4563817714a9064e282818f0a422b1c00b8015110a1c2c52c8a5d090a17c20c7c185080d01060208a608313295402a846880cf019c03683b280e701ec03983b282ef00241578a5282e3294c27581850af6070408d416f89d616020b5c4030356))))) (q (q (q (ReplayFast.packedGroup 6 0x2020f2ca530b3a12420f0c1a305fa295a0eeca5f068a183a0ecc00914a507561c1815483a30b5402a821281ff159c07f41b989d60f32040ca51056e02040d541b7857a17620c0ca530302085408d41af8ed629820d1c2c3143a29720d0c37f14ad067e0fc8c8702da07a46308c5f155a322201dc03b14a503fe07f8a6080ef005403b40e581ca29520bbc17714bd06762048a5e82bf057c3d1419b861a29520c9c2af14bd010e4ae804280671f74019414b88b2052a0c7c2af14bd06362618a5482ff0d0420b4175889a1bc20b9c33b14c1018e1c480628107020c5294149887e0baa09bc3430b0501461a28050825b057413840af815e37ca094c6ad14c104860ae816114c228441ca4119803a006406a41038072040a03fc47d00fe07c2089ca5f06ae2aac2554111850a37f46ff82cb1b9613d2084c1b7090d03fe2de862716261232077c78f14c103b650888de81cf155c181818e81c3297425a8aa70931035e003843b03d901ee03d806d051902e60c285570d621be2057cdf50d1e16ba044c1c114a501fe0f585e480f329641a085f680e7106402a806880e310cc2d5831480d704ec27e405980b22972033caa90411019614a8a5680c702243be4059862e0ba2025c55b0a96123a014c09705be00a40d5404390361952003c00714a9004e52e80630355004652b83dd03560f4c03f828e800f012c529800714b6002452c4007800e148c33b8a5100e1001e28e804b14a602bc0328ac70b221634282852100d60044003804300261a0c02c8a59090a296407a8055018e10bc16a8a5680cb294433b4059899e135410b830307660ec423f811302a229641588055025615f4063404392c62584332401381260bca008c0670086061c035804b14a6148428285230b1a1644563801300ca276c008809305e5004602c801101dd01660d3804f0d062964242817500b2294433b4059830e039c039817f03be187447d89070cca067402c4043830e01ac44885210a0a143c2ca858d0b222b1c3438677018e1a0c3428a5100ce004c4eb817f059e19941cf8001033e0f5c0d3804f0172024c52e865f01da010c052807900da04ca052ca5d0356100c2bb40678cee294434286830d0e01ac0258a530a1e16342c88ac70dc615cc05286650002085c06b806680d7012c529806b015e296c07f804b14a602bc34286870a420b3c52e80e1034e013c3428687059e29740e6830d14ad03fe00386e30025038652d83030d4a2962057c00914b101ae4488a3b083e19dc52886850d06031c29085050a1e16342c88ac70cca0e7c3cf800107a21ce452d81a7042e013c03589d712c225940cf8a5d01c2013c52d867714a2024c05782d3016e0b7a057c3d1018e19dc1da807b01fe055c0b9840f023202bc25640e1817204440c6857501fe16ac25a80e111be0f2c17a81ab081e00bc084847e82232974528849b0b5603fc2ba406b912228ec33286850f3e296c1cf83d10096294c29085050a1e148c2c68591158e001c0358013030e0ed4376865114b203fc13080b5063a12140ab862f14d604ac31e4109874a1aba05fc661026d02e6169813f0cc204da057c02702110296003804b14a61b8c33281d50ca1019e343868500ce1992009c06b000e061c0258a530a421414291858d0b222b1c0328a59090a03bc52c804b14a600240358007030e14842828523014a28ec0258a5311221a0c52c8055001201ac00381870a42141428785230b1a164456386e100261b8452c805500120b4c16f8097016e089405c80af060e06ac05f806d018e04da05fc129017d004e09086770d0a19942568a51073e1394088801303a21a32090c6e114b201540048097015e0c1c0968a5900aa025c09481ab074e0484022412d8cee031c3c28a50814b09843a180a50cee031c52880450d4203d407d81ab0842068a094c09f14ad02be1d983b1015e24dc39c863a81df29640048187034e0004181847708f20ecc1d884e502a2044c53580b50dc21992039c66b034e013c217406b81260bca019c2bf0a22097a003c67714a2024c003401388f20ee41d881510291001e03984cd099e1a140638a3b0096294c448806b0e9a1a0c2918505006619dc52880e7000e2954290850f0b1a16445638a59001201540d780ef0cca0e7c088835b085e0ac418e82d309960c24009847902a218fa088c3d107620c2422d863d099503be38782ef03421522039c0c70096294c035874d0d06148c28280330cee2944073800714aa2b1c23b847d060e0c0c077893714b20154039870f05de15240cc81df0342082410b80b1022101ce52a850501de23fc291804b14a600cc33b8a5101ce001c563847706121a1434388910cca132c18e8073158e0ba452b41118b12066a077c5230a0a012c52980330cee29440738007158e11dc1818309112201ac3a6868314aa14842c6859114b20154077870f05de15240d082170efa295a077ca590d0a031c332839f09961ce42db831d06ba0dbc088883314b902be52a8a59025a015403683a6814b02bc052864e80d714140198523016a19dc52883d30096294c073800714aa1484287858d0b222b1c0638a570b461df414e812908ee1394207862107fa0eec077806a82930ff4535412994ae0a64183830303262962032c4cf00ca085a077ca5500921a0c06384cf081e0ff407f86350266) (ReplayFast.packedGroup 6 0x298200bc00f002d034e1cd8a5e8087214c44780428153295c662837f0a35028e08e82a08117295c662837f042102260f28a52810f2974219826080fb28ec0ee875880bb156c2a38172809700240444047870a022a019c4d314a500a620f8132802b005433b8a50802b1a0c52f843b14b2001c00a8a11018e00a40198a5500aa035c0f68a5314b61e442a28a370d0a1a1c44882cf008e1d7c02e81b106521b8c124809314ae06640be8493095208f416a82bf0072158c0fe86330096085a02ec01514be001c52c843b0052031c0198a5503da296c3428687059e011c3af88910a8a035c529879100aa284402e801514be001c52c843b0052031c0198a550d0a1a1c167804701ae294c370808714ad01761778a5703320b5408b820903fa01f410b80d9063603d405f82b700ba02a423c4087830e10ec52c81ed14b6151402a82d501f20a6414e82970186107420a840f09c611dc03ec1ed042e0c0c52d40478d0e1994131834704f21992019c687068e12140af83688053297c00a8a11018e1a143438891059e01f452a8033000220cc42985bb0ca204b410b80ed0146296c2a28a5914aa015444883090876024c0238a5b0126151452a8055112228dc184843b000e10541e8860b03ee0eb41e58029051e0eda023c135025e050409f813d02760b6c06981ab00f20a540fb403394b2297c52a805500fa1a1434382cf112219dc51b83090876001c00a8a11018e199419381b30c5603a4242897f01ae07b45298791006605f40c386e10e3a11e43e881df008e03d42bc827d033a021c0ea40339122001c52c81b3053604ac242843b01ae294c3c88243095229640d98485000e10ec06b8a530f22090c0f68a5b00aa224418481870dc211e423b8033024a13a407682e3063a1e840518259020210743ab814b02a214ac1dc41d5863602fa023ca5b0126121406c852b0546085c1e985cb008e1a8437f80fb0c1505f652c81b3090a295402a82ef14ae066416a8117045607f40c681ab042e036407a412b90b621741eb403394a6224445381d502560f5c13e885b0066104a095ca53061224dc42e829f082501f652f8a59002a01f42428a5f14b2062452b407d80fa241c47d841f0d0a1a1c167830914be10ec52c8007002a295406b805503da0cdc5298a5b0f22090c2a2817d000203643328327077216e4095417d833a2952095c8f3073a0fb42f68862823f08f42b1407d883e1a1434382cf112228dc52f8a59002a2844063811f083e1a1434382cf0612297c21d8a59002a00044198651025a296c2a282a9090a01f452f8015087615144488a1111b2001c1db8a59090a028c27484e514b2031c52a8055026604bc16d812b02fa11e2154c43b000e067452a411f8cca0c9c0d9862b090a047c18e825914a9047e52c81b3090a224421d800711b20d5c051897f14b206cc2428a3701d2107c184843b000e0aac06c811f14b207b452a411f8772295402a8337026604bc37e811f027e0aa2155c21714a9096612c8a5885530b6c069407d89a201f423b429f94b6151415f87dd0a2201ac0fb83b1006214ac28c41ed83da076214dc349087607540f681d914b509264bd862c817f04c420f80be81d3156c35b824914b5021e15b80e9064500563418a57018e005420f8a59024e295200ac015001a0a6c52d887f0e76021c52b84ed053e0e3449783d6824f0154093429f8536295c52a8015001a296c39d808709da149c52c834702ed0a6e0318a56852b24dc1eb411b802a003439d81148217294c0bd81bd0d6a042c08d40b381660f4a149c181056d0a3e16982db081d01fe079807e851b13dc2a740f381e611da145c23d0b8d08ae52a822b02c1019e52a819704e60b5402a806682c3295416a85c082bf0584192815e851313ac0e0846483df372c27b81ee808329842a38435047a0102142c54b04ca001c222853884ff1c6c6c6845484fb08f452b427980020672139ca5500aa094a109ca5d06320ba20f2c2130951057602a82de82b7294c0ae815b136a179c0f24271853e295a137ca6110fe12ca06fc4410b4101e652c80790682106402a80df066d075e0eb81d084cb106c56382f68317062c52a4263906616fa084c109015d098652e8317094a0382120c44d0481096e2968d8d1b31075619e81d484b301541ad421b849e086a129ca55032e18c2068c95b01a1025604a86668493284443f89ea84233344673420389f608420c5c18b042a080a094c12914c108be52c83190d7507fe52f834106ad01d60ff8a608097000450883270eb608bc52d804b00ea091e1808766840f06a41cf8206846f37cc1e08df4846b29646c685c30a5d08ce530875f01a108c61128a6a845f036435c422d859e04a20cac17d0329088e0688a5c843310cc232421395e212520a9c44109b9013e52a81cd009e066a00bc17d002e1cec2a3826481df156c2ab854714b6221407740b18c92296202ec0b100b9048e52f848506ad03e611e83d280bf017c07c8153024508462e885e901a9083e448812882571dc431041238256048a106c487000602ba103c5dd0085080616780d0837f068c2ac40dd869606fa01bc4eb01b900ae10c8049027a00dc01584b083f7114416341f9925e1e1a0fbc30703b60eba094ca1102522bdc24641f18d2607be3ae8dfe83d716541a081d483cf19d449380c7126e)) (q (ReplayFast.packedGroup 6 0x1d34089805514ba083c16a80c70d8209840cb84a10d0e1a1401982170182018400d8158806729740cb8001063206a407086e1080608ac01940618e9a2974063811304c20b5409380c10142107420a867f094e1a642b080e1027e0d5436c400b802a04b2001c68314b2295c16a818d0186013c52d8a610a8a297c52c805514ae0b54071843b09ae33bc2c6859100c601f46ef8bed014605547048dcb1cb231d40cd8473012e03e40fe800b1cd612140d68e8d013e12b462f8d7909ca04741388205000607b43a0817d067214cc2a68089048e03540d58061049e089410c85b30d46167c2b7815b03a604e421b8e85063e10541af40c394c2296c1c380e3009e297c52c8a5700c601f46ef82d500aa2fb4051814302aa38246e58e59033611cc04b8e6b054612143358281022a011462f8d79015e131408e867702e62f640af80c30cba082c7468cef0e8205f419c85330a9a154c0ad81d3027210dc742859f0d4616cc3ba8d8d0dbd02262428a5b0cd6069c0b18045007206ac183866301fa0f0c1de8479081e061c113808881c7013c52d8a6114be296452b806305aa10ec2a281cd0396085c1518759090a0c0c267824701c6072452f81cf0fba07040278a5b14c2295c0318217060610ec2a281cd03961d642678477030e00cc0718a590546121412382b700aa031c1a9822b050609620e4c1ab031901f621d818900f9070e0e485db086e04e40e181d2800708c400181f682b3100c0d5809702b2133c18a4067823a1754033415594b629841c18a5f0b2a055452c41c3838607fe2b781d1065a39aa0fdce5f039107de6f98df5015e0f241e0821e83af09d42b441d18cd215a20e4c6691ced06fe6f68e02834b37ac29b41998a2e146a0afc15f0801063e75a845683173ad4281415d9d6a0cba0adceb708ad052e75b850282733adc197412f946e298203eca3700f900de0e08036822710ec11141098492296a03bc00d00ed03b60fb8a5c81d3030c0ae40dd887203a2061c0b1029501ee03d80da814f09e4331404f809e297a033c1c90e7d013e033804f0b2a029a027c04f0186019c07680dd14ae0b540628109089e11440fd83fb01421df40898a590832015409c877882270d0452c410981da044c033834114b103b60278a5300122962061ca6110fe0a12027c06714b6013c52e80c3034a2982061c38302aa2962027ca5b00ce295c07683850186013c35440c394b6019c06181ff14b103b652d806702aa2962061c067039a072c152815514b1029e5308891050900ae0e082d50055027e1228485031d016652e81970382074410a82d500aa014422282e900b2084c25080c10afe027c053812f03ae0d54368406794be295c16a80ed0212070403381090382295c16a815b034a29840318a590176062c0288189090a029c1fd82a3048e06ac0c6406794b621ec497868314b2019c02a818b031229741bb80c3068e096a061c927018e107c09384850185063634180c70d81056e0848a5714ba019c52c40ed821228dc5308a5f038228ec07640c3883e030a084c19914a60424021815b0e1e19920adca5314be29640048a5b14ae018c0c4848515d61f74376815b0212010c30482d5136a00cc248803902c60fec15181a7048e0634332419994c22244142418d80aa06340638257033208ac3c68117035504265298a5f14b2002452d810914ad058e02a81cd068a00b2084ca5d009e06240318a5d0896084c0d340a982c60422009ca5d0dae06fc009400b801602a2138cbed18ea1dda0bdccc308a505a60bd848482cb336c1388cd88047008c010811482c7058c0b286bc82cf059c0b486bc8513006400d8114850b29844fd874d146e0f1427089630cc9040652f8433020102fe2748621017d05561a0815483b3297c0ec80ed0b4e1104173427f84fe374a0ebc19103ae12ea140c063014d09f63a68a60849f33141278a56834b1d3451b81a480eb2984222859500e909e607e875084ef372c3ba419f8e7a067a039ca59068201ca132c7930025098e6f983c91be908666c08218846337cc6fa810907920f04118424f8702093a0eaccb703a908660ca821884b7297c21d819284b309dc06b425792be19e20e3c93707ee249a01aca53034e071c01a414188060502129ca57198a0dfc22941b18c0a06c2128c37f0cf5093e666837f0da907be0f78692844711042198222849b178c36b4249812616b20c0ca5309d606020fac2bd030a13ac0e081f48413082452d42439b060a02116c4eb0e0907be14681ee80cb295c37a8064839f073c52a41158b86296202ec05d022908660d88d8d1b29026620c80988183028402a82b701820d4a107c71304a50506219847a816305043868c75043501ce20c8a5914aa01cc058420987ee15e2100c5570d6507de2238319092d07b60b9861283cb159c11e828483ab33343c5411d823a1c3463a87768393028c0e441b19b621c520cfcdb10ee506766d88530832b187c6cd417d8ada096a005c19f001505b60b68cba82e705b465e415f82da002a0aec25104ad054612884308297094465c4141849e093209ac24f0541047608e824c825b08b4530412b84022982092c1f714b501de00c807682030a2452f40f982ba295207ac21914bd03b62ff8a5e81a3034453040e984720652035c06b14a103361078a60808f033402340d784ca) (q (ReplayFast.packedGroup 6 0x1c06e4095800e03f2048c007013d01fe00380f880f7001c0814033800e00ca020c007008101de00380d680eb02545304073800e06ba037c0070eb101b64b28a6080d72214530405f800e0bda02ec96714c1016e09f8a6080af155c30c400794be001c52b403b89ca093200bc5470876005c52981c5007500560e3863a800f001c52e801480770bcc52982bd00fd001e0038a5b03ca03641c48a5914aa062416a80e4800f29640038a5300122952003c2f3007205e452c80070166121201cc16905e5008611e8a61112208fc51b80d114ba03fc0cb82d5047608e40108a5880630b5452e81970043297407680e48017295c341801f14a6296400581eb14b6002452a400b80161a1c063801f14a629841938a550042002452c402194aa0b540008a5b008e085c0394013864e2982005ca570d0a004c0d186870226002c018800b0d06044c33b80130346031c00f859502d208f41458547014e0f541f0856300420adc0438a5880430e341c58547020a0d3401282c701e200ec010805b07ba021c02b40318256295452e80eb05aa065c03d840280171a0c0058a58804308e404e4013922a246c00f8a5300ba2984244848d0142110452a86850d0e0b3c010801300122962009c3ef07ca0fac2c983d914ba1a0c33b80910ab6246448d8903018e007c5298a5b0412024c02f8307076a004c07a82f109ca218401c81050c5204ec310814d0149008652a80c70042295400f8a5300122962010c0210396073403740218d3e2962009c55b0396073c0e684cf0042178c15f82b7002604cc098806d00920932010c55b07ee024c03582a50062093402f83cf004101be52d83f7054a29641a083f280bf0c24459857880bb007c5298a5903d6296c0048a548043024c010401f803e2952022c0cb008900860548860803f295c00f823f022608e411d83490325007e1798003057a29641a0813700ba29740bc8075112228dc05d8019003e0084046826700de156c02f82f30006006401082bd003e01bc2ad8a5d02f204dc03a819706820f9c1f283e101be177c372812880bf01dc52c8a5d05ae065c0bc82f3026e0d0415e81c1034e1aa407683190ac21b94070836302a6037c0f184ef07e20f6402f40bb80ba297452c80bb00ba021c52c40bb81760f740dd81aa80ef03242ef83eb01be1b9403b405f80be0432094c0ed034d01761798a59026e0d0402e819281e713ac0c280f30b890176179844108760c14530823b146e2844448812900b9019e5f6814300cd06764488a60833700e40fc419594ae0dfc6628caf014605b404581948007000c1794195823a07520c8ca5b060608220c7c78b034101161a581cd0089062e05885a90e4e32bc0c5821a819f294c27580ce820f155c083418b800631ca08dcd790431039e52980e7006902ce2a3811a800f297c003837a815b02b405941558452055209fc43b035d03763ba872b01b9043e01e813f021d05a60018a5481fb03f43ba8243028a037606e809702d1061e2d986a30b3e00f409c815b0206154c2a6860501b905fe2c8846082c708642e985b30e561a8c6f3869504d61ccc0eb816282d3153435185530b3e058e07c803d0272056e12a8a3b03a505666bc8144813f027c530407f89d6061403f85c482ab08840d5414b807a043c02885cc825b167c01e405180a23962061cddf018504462d98097059604b2061c0c3012e379c0884145848609fa09fc32d1cd61732096cdcb0e55049e2e6810e81bb377c06e410f9d0e175a085ce850315040e742814a807b3a142eb403b807a00ea07ecd83032903e6746815a81d33a340c740e38f12069206ec19d0349033619c81a4818b1e2429940c38e7a3752054c10314a1029e50881e080ef008403b406780ce2952050ca610142123204cc09903f5028658984888113008c044409f8a7a157c06b409989ee07c204bc763037d022614481450d3500de01b8a5e810306f406e407d8806043c0d54071995e317c07486d5034101a614480a88067298451d8e5914be3a342ca80331c121b4a030cd8d0dbd01663ba81b100460a2415686d480a30cb434e404f97da050c074402b877a0f0c5354003800621ec52f802b129629640bf804f14be000c52c800914a600ac4a5887b02fe096a027c2e7088205da015ca5f000621ec52c804b001201540ec8a53147600ac52f800314b20024529804f09d6012c0c0805510f610ec12d817f018e107c2a3822d03ea0af40c287a50f2e06ac149808d04d204ca015ca6105ce0c44137844114ba295c0d184e7032600ac16a8087014a0d5415940339cb2070a009c1df0fa1002e06280988007000c52f8113087609f2001c68314ae000c529804f14b2002c52f81c109d60144019801305aa0632009c05900262984066896512ce199202cca590006294c52f81c10302295c06082d500aa12840c884850325004e52d854514a60084009810b054500ce51d85a68027296c18380a680171a0c52e800b0866297a005c00314a6002c0fa8a5e801729640018a5314b6013c52e800b0e9a224451b8a5f038213ac0dc83bf0026008423284ad0cee079c20f80c7027600842758055010201a409983ff07fa0b4c16d809b02d201c2005c00314a6298452c8a5f00b2295a001c683000600cc3438891146e1a14005403394be000c52c8a5714ba296c139804f0fba) (ReplayFast.packedGroup 6 0xd3406c866a805b0bcc04686e700ae08fc05d401f9b960564398809703de030c00f400d801a0b32015c00d014100a60068074804f003402e4025801a01b200bc00d06ed004e0068012802300340ce400f825e00361798a5914aa00a452f8a5b0072024c006843b0a8e031c3418055001e0a8c52b823d00de158c08b80a900c6024402f858d034e12141818767021206ac15b83fd06a60c2c141822902c1003e52f801714aa06cc0ba866500862972006ca5f14aa003400781cd002229642428053005a0bca008ca590052297c01c8a5b05e6024c017802714aa07342a38017006a16342c880250a3e142c01b804108e211bc27280b5075e00ac21080108083297c52a81cd004e10ec25640378a3e00a452f82f314b600e4049843b0a8e005c07d825f08e212b2012c02914be00d42c88a55039a00e452d82f3004a009c2a38017006e0ff40208a5f0876005c23784ac80830ee4020847101ee055c207828f016e19c2020ca5f087612b201bc02914be29540e680270876296c1798093002e1bec256403594aa297c21d81cd001e0034091402985e6295400b803914be10ec01a8a53038213ac067892f10f6296412d808f0f4a00a40cd403594be29540048a58803f09ac00f4033995e295c662837f01b9008e08880690b65007e399856f029601fa00bc039003e294c52f843b045a0bcc0598023002e00d405e80c914aa05dc52c401f94be007c52d8a590012295200fca59003e297c0048a54803f295c00f867717b21a0c5f682f3007200dc0db8c5f028632bc011809306c2297c2a3805100ee33140a8813500ce05cc0af8613009e063c1368d7902fa33bc038814f00b616342c8825f1b963964704837f052e01043778033011239ac04a405180460bcc00f80390126151c01b86230e020a8c0b780af1c12377c0288de70d2a396433b8bd9026a1a0c033817302be32bc30981b718be013c0c7826d1af205f46e582910a9a050c5f68cef00e208642d986a30105014667786830cee0bcc01c8d79036e050c5f68bd91b9600e4038814518be32bc66281510dde0dfc52b4037847a295a019c2f31cfa10a423185fb0211008e011823d14ad008e52c868314ae0bcc0a18bed1b1a35e46778039057a031c33b8bd914aa01c408b85d3003e3824030805114b6372c6c68d7905e633bc01c82bd18be008c02c87410dbe00dc3ba80970d46396452f81e9195e05b40af820502fa01ac2a68ddf1bce151c08f8591150e0ae416080331be637d411b8263015e076c18f830b01ae05541b8832b1cd501860288dcb1b1a0bcc6bc8039057a317c6778caf14ae00dc39585d301ca04745f68682806f00e41798547023e014452d8a5f004616441608115006e0f1c06d4059807232bc0f4816d0c25014617982bd14be294c0048a548047007c01c82f30132372c0428e6b14ba377c67782bd18be07a4657816d02be35e410285471c120164309874102fa01840118e7d1cfe02b44d681b5041a01ac3ba85b30d46363402880e480c335e40304059823a02c45f68bd90cd9008e6c680991b960214735801f05e6377c6bc82bd14a633bc72c8e09013601cc148854d0aa601fc01e859f0d4616cc3ba80590046059c101809c80e7026452d82f314be10ec0398cef150e151c6f98df50d1e0e4c09280d5013a059436a409d80720bcc52f843b00e6026452d8389070e0af462f8caf014a0bcc52f843b00e6026452d8389070e0af462f8a5503ba03c4661809d0cd902965f6811d14aa16a40ee80d0813b2f640c5409b803e38242e981b1013a01a4052409985e6297c15e8a5300122952042ca5f087601cc04c8a5f068a021452d82a302ea295204cca5f066a021452d83870712085c52a408585e6297c15e8a530012295200fca5f003e296c0538a58803f295400f80ab14a5020e72c81fb03fe043c03f4081859615c2035cddf0189015e0c282bd0d62021201bc4f90d160a9c543830a80530af44bd897d07c61722002ca530202294c17980031af232bc63081e902da057c67782050052296c04982bd0172330c52f8433010606dc04f805704221d040be8107028e155c2e285eb01e6372c704832d1cb2087433b8bd903161b5408d80cd0a9a1a0c1798093057a02e46618bd903161b540c2855704ba39646578bed03e603840a285f50d46074403f803d000a0262014ca530052020452b402981d201ac179892f025e294c07580d3068e00dc09d809b005100de17980e914be294c069892f00d60d1c01b8739013e13ac0b8814114b201543cb40eb94a6297c069848514b103a6179800314a6151c12080b301d1032652d80c914bd00a626f83d7018e00a2074ca53030a0bcc52f80d3006a02f4203409f83ea0bca028c5d30e56379c34a82870e66027c2b78051024e01fa065c6a3050e032a062c0c501c60b2c13b40e7803e3822065ce5914ba39b419680ca819b372c6ef80cc81cb295c662825081bb16a406e405799b21834125805681c332bc15683dd02f5037e0da820d0815037667786d481b3296419f822e81af372c04e40cb8aa6032a068c0f11985032e096807e80f700f403f4007800e01ec085407f800e01fc07440c981ce0bca05dc54701de2982054c2d902fd029e0f582f280bb0174119406d80da0482003c15b02ba001c09c405b800e016a052c007030d027e0038162813b)))) (q (q (ReplayFast.packedGroup 4 0x4400d801d0182008c52f800914b600bc00c81cb042e00043328013004e00ac0d1803080330bcc6bc8d8d0d0633bc0018caf001e296433b8bd900ce03942e9828914be002400a8a571bbe006c00c8cc506fe06645f680a302da022c10582350e821b7c062819f1c121a1402680c700220b54014811918be07cc1298709006a0e7c00f80271cd900d61e8858905bd00ce52982bd0c3500be17982bd09fd008e09e82f2802b0bcc52f8003003a00640b88a590012372c6c6809f18be0a246bc802f1c121a0c5f681951bbe1b7c3ba80150d062fb408e8003195e33bc07240158ba6008c35182f31cb200bc70482891af236340018a5f013e317c3418bed032a1b7c00d8cc5195e295c1bf819903d205b4045820b003208d452c8ddf018a153408e801514ba00740b880091b9639ac041859f0ade01fc01e8e7d1cfe26b406f80330ba500be1798a5f003a00640b88a590012296c52b8149008a0a940c88047034d005634182f3198a000c6578a5706fe06646bc8a5f013e317c0f4816d0116082c0a4801d003205c4144801b001e2fb409e8049032a04746ef817d002200d420f8a591b1a002420c80c10dbe296c6e580c70cee38243ba80e30066174c011801502922964242802f007e03c418c862e802b041400a8027019500d61798a5714be) (ReplayFast.packedGroup 3 0x296c52b85570dba317c0ca86df1b96296400381150eea16cc6628caf06fe0664051816d0116082c0be8291098a38242a685530d46167c03d400785e6295c16a818c800b0bcc52c8ddf198a000c6578a5706fe06646bc8bed014605b4045820b0002003c52f82cb0012012c5298c610302039c0c28195040205f46c68dc905221b7c0058017005a39640028115098a153473587750aa60204351859f007a001a005c2f314be012c004818114ae0b540008a5d010e00140cb802100c900061798a5f00161a0c0118a5714b20134000834d018d000617980150052031c33b803305e6003c3418a590d0e005433b80c714ae)) (q (ReplayFast.packedGroup 2 0x4406386870d0a19941038833085a00ec05f400f94ba021c0cb843308060f740d582650932060c2b185610ad60c6412e816b04f619ac16081550e41002e179802714ae000c0078563047e00943324009804e002472c80430cc900260008a59000e06ac52f8d8d00f20bcc00080af1bbe35e45f68003000a) (q (ReplayFast.packedGroup 1 0xc52f814914b2001452d80930aae001c00782f314ae29640028a5b0aae002c0048e6b032e000452f8433000e01f42b585610356009c006805505aa) (ReplayFast.packedGroup 0 0xa550d060bcc52b82d50002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008806000084040000800000000004020004010000420000080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008806000084040000800000000004020004010000420000080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008806000084040000800000000004020004010000420000080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 53, 58, 76, 86, 101, 110, 155, 174, 182, 187, 205, 206, 215, 219, 234] 0x40008806000084040000800000000004020004010000420000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j7.mp hpred)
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 55 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 54) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 54 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 77 ≠ false
    have hv : Q7.OrbitH7.ext p d 77 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j15.mp hpred)
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
