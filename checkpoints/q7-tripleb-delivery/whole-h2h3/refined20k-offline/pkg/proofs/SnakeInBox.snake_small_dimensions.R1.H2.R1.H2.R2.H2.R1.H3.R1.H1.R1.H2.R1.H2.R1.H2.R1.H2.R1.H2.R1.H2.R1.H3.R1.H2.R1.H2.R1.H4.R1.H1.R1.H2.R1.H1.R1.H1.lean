import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1a23346588d)) (.fork (leaf 0x1d21c434867) (leaf 0x10960b264))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xde19c17827)) (.fork (leaf 0x1822844f899) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x11518d) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x124818)) (leaf 0x17a2e45a835)))) (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xfa1d42a835) (leaf 0x1398c2))) (.fork (.fork (leaf 0xc611421803) (leaf 0xb7d68236)) (leaf 0x17a2b45288d))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x13e2744d88b) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xee5d53a8)) (leaf 0x17a2b44e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1e635c69893)) (.fork (leaf 0xde19c2782f) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x17e2ec4f89b)) (leaf 0x15229c52889))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1e23bc758af)) (.fork (leaf 0x1aa2744a893) (leaf 0x146685286))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xe2dbe24e)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ba36c6685d)) (.fork (leaf 0x14624c41803) (leaf 0x13065927a))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xc7d8830e)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x640a813024043084)) (.fork (leaf 0x1ba2744681d) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0xfcdf23e2)) (leaf 0x1aa324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 2 2 (by decide))⟩,(up h 86 [82, 94, 70] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 17 6 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 14 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 6 6 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(prev h 21 7 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1e2344668c9)) (.fork (leaf 0xfa1b43584d) (leaf 0x10de14426))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x20238440861)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1f63bc758cb)) (.fork (leaf 0x16224447889) (leaf 0x14167b284))) (.fork (.fork (leaf 0xe214427849) (leaf 0xdd5b324a)) (leaf 0x1722dc53837)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1f23646a8c9)) (.fork (leaf 0xfe1ec3585b) (leaf 0x128649276))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xc0d7a2f2)) (leaf 0x15e29c4782f))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x7)) (.fork (leaf 0x13a26c4a81d) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x12d82a)) (leaf 0x118a2f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xf61cc29833) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1b235c6a8d3)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xe75c738c)) (leaf 0x1f62f45d8b3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x116a2b)) (.fork (leaf 0x15a2444688b) (leaf 0x13666527e))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x122814)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1be27c4d81f) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xde1a433863) (leaf 0x102dfe260)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 12 7 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 4 6 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 20 0 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 15 6 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 23 5 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x104169) (leaf 0x133836))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1722dc1c837)) (.fork (leaf 0x1422744c821) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1f23a472869)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x12589a)) (leaf 0x16a2944a835)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1b235c6a859)) (.fork (leaf 0x1ee1dc33837) (leaf 0x124e42274))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0xbcd722e2)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x2023f47c881)) (.fork (leaf 0x17627c4d893) (leaf 0x149862))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xf25dd256)) (leaf 0x1822fc5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1aa34c62895)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x115623444))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1f63ac5d8ab)) (leaf 0x1d22c454889))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x2023c4748b1)) (.fork (leaf 0x1aa2d44a815) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x128820)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1ba3344e85d)) (.fork (leaf 0x15226444809) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xcbd9031e)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1322240c809)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xffdf825e)) (leaf 0x1ca33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(prev h 3 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 128 [126, 124, 64] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 18 7 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(prev h 7 7 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 22 6 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1ae354698c3)) (.fork (leaf 0x10616d) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1da3345688d)) (.fork (leaf 0x1ca2b452825) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x340580a012223846010) (leaf 0x143856))) (.fork (.fork (leaf 0x104151) (leaf 0xdfdb836e)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1f637c6d85b)) (.fork (leaf 0x1021fc3b85f) (leaf 0x12c651278))) (.fork (.fork (leaf 0xb212422809) (leaf 0xc4581300)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x6604c)) (.fork (leaf 0x1422744681d) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x12e8ac)) (leaf 0x1a631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x138840))) (.fork (.fork (leaf 0x27c2f82003f0740d81701e) (leaf 0x11a804)) (leaf 0x1d62bc5588b))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1422644a889) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xeadce252)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1e6394718c3)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x123816)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x105603262)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(prev h 13 5 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 5 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 23, 15, 95] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 16 6 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 24 3 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1da374688cd)) (.fork (leaf 0x1d21a433849) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1622bc1882f)) (.fork (leaf 0x1c22844f891) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1e23a4728a9)) (.fork (leaf 0x15e27c4788b) (leaf 0x141852))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xd8daa248)) (leaf 0x17a2d452895)))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1c23646b8d5)) (.fork (leaf 0xee1cc33837) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xb9d6c236)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1762744d893) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xf05d9256)) (leaf 0x1161bd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ba354698c5)) (.fork (leaf 0x1021c437851) (leaf 0x114621440))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1ea3945a8a5)) (leaf 0x1622a452889))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x114a27)) (.fork (leaf 0x1aa2744c895) (leaf 0x147e88288))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xe3dc024e)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ba3546689d)) (.fork (leaf 0x110a1f) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xc9d8c240)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x12620c09803)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x10218428821) (leaf 0xfedf625e)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 11 5 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 2 6 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 18 3 (by decide))⟩,(bitC h 29 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 14 6 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(conC h 7 (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 7 3 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(inc h 22 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1e234466891)) (.fork (leaf 0xe21b42682d) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x2023f44087d)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1a224446889) (leaf 0x14267d284))) (.fork (.fork (leaf 0xe214427811) (leaf 0xdedb624c)) (leaf 0x16e2cc53837)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1be3746d85b)) (.fork (leaf 0x102a03) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xc2d7e23c)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x5602c)) (.fork (leaf 0x1422744a88d) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xf85e925a)) (leaf 0x2023045c8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xb1d5c2b6)) (leaf 0x1d62bc558a3))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x13225c4a889) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x1298a2)) (leaf 0x1f62ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x202384688a1)) (.fork (leaf 0x19a2b44688b) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xd1d9c244)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xd219c23827) (leaf 0x103e00260)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 13 3 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 5 3 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 20 5 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(prev h 0 4 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(inc h 9 5 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 19] (by decide)),(inc h 23 7 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1d61ac3182b) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0xbe16c2784b)) (.fork (leaf 0x1c629451883) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1de3b47586b)) (.fork (leaf 0x11218f) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xdc5b124a)) (leaf 0x1ee2e45b8b3)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1f23646b899)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x126645274))) (.fork (.fork (leaf 0x109145) (leaf 0x11d88a)) (leaf 0x1de2c4578a7))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x2023c460881)) (.fork (leaf 0x10f19b) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xf45e1258)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1b235462895)) (.fork (leaf 0xee1cc31833) (leaf 0x11762726c))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1ba354668c5)) (leaf 0x15e2b45588b))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1ae27c4c897) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xe65c5388)) (leaf 0x1f22e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x1be35c4f85f)) (.fork (leaf 0x13623445883) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xda14426845) (leaf 0xcdd94242)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xba1340e80d)) (.fork (leaf 0x1be2844f88f) (leaf 0x14e86c))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x1308b0)) (leaf 0x38c398670c818e30843046))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 12 5 (by decide))⟩,(up h 91 [92, 89, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(pinD h 4 1 (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(bitC h 12 1 1 (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 19 4 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 15 4 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 8 4 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1b635c698c3)) (.fork (leaf 0xfe1bc3584f) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1ea3545a895)) (.fork (leaf 0x16e2bc53827) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1a626c49883) (leaf 0x145683286))) (.fork (.fork (leaf 0xb615429813) (leaf 0xe0dba372)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x20220430841) (leaf 0x13d84a))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xc658523e)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x79072)) (.fork (leaf 0x13a2544681d) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xfbdf025c)) (leaf 0x1a632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0xfa1d439855) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xb5d64234)) (leaf 0x1d62ec5582b))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1b22844c889) (leaf 0x14785e))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xecdd2254)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xd55a3246)) (leaf 0x16a2cc4a835))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x14227c1081f)) (.fork (leaf 0x14227c4e891) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x106e06262)) (leaf 0x1d63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 13 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 6 3 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 21 5 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 1 5 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 17 3 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 10 5 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 24 6 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x19a32c4684d)) (.fork (leaf 0xf21a433829) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x620bc1682b)) (.fork (leaf 0x14227c4c821) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x15e2444788b) (leaf 0x13be70280))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xd7da8248)) (leaf 0x1722d44a835)))) (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xf21dc39837) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xb8d6a236)) (leaf 0x1da2f45688d))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x10ea1b)) (.fork (leaf 0x1b627c4e89b) (leaf 0x148860))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x12b826)) (leaf 0x10f1bd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3a43c86d0d41a630849052)) (.fork (leaf 0xfe1bc2782f) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x17a2d4568a5)) (leaf 0x1722a453889))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x1aa25449815) (leaf 0x144858))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xe35bf24e)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1c23746a89d)) (.fork (leaf 0x18628c41803) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x120810)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x10aa13) (leaf 0x12f8ae)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(inc h 11 3 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 2 4 (by decide))⟩,(up h 86 [94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(pinD h 18 0 (by decide))⟩,(bitC h 29 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 105 [106, 109, 97, 121, 73, 41] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 14 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(pinD h 22 1 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1c234466891)) (.fork (leaf 0xda1ac2682d) (leaf 0x10e615428))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x2023c440871)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1de3ac6586b)) (.fork (leaf 0x14224446889) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xc214427811) (leaf 0x12681c)) (leaf 0x16e2cc53897)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1f23646a899)) (.fork (leaf 0x1f61ec3985b) (leaf 0x12964b276))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x11e80c)) (leaf 0x17e2bc4782f))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x4e01c)) (.fork (leaf 0x13a26c4681d) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xf75e725a)) (leaf 0x2023045e8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1e61cc31853) (leaf 0x1378be))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xb0d5a2b2)) (leaf 0x1d62b45588b))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1ae27c4b817) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xe7dc838e)) (leaf 0x1f62fc5d8b3)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x2023846f8d1)) (.fork (leaf 0x15a2744688b) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0xd0d9a244)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xba1540e815)) (.fork (leaf 0x1be27c4781f) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xd219c31827) (leaf 0x1035ff260)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 20 3 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(prev h 0 2 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(prev h 15 7 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(inc h 9 3 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(inc h 23 6 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1d61b43582b) (leaf 0x10c611266))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0xde19c27847)) (.fork (leaf 0x14e29451883) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1d239454869)) (.fork (leaf 0x10d18f) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xdbdb024a)) (leaf 0x17e2e45b8b3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1021e43b859) (leaf 0x125643484))) (.fork (.fork (leaf 0x103145) (leaf 0xbdd742e6)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x2023e478881)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x159eac292))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x12c8a8)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xea1cc31853) (leaf 0x1368bc))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x17e2ec5b8b3)) (leaf 0x15e2b4558a3))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x16e2644b893) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xe5dc4250)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1922a444809) (leaf 0x13466127c))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x121892)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0x102131) (leaf 0x19222424809)) (.fork (leaf 0x14227c4d88f) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x1005f93f0)) (leaf 0x1ae324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 12 4 (by decide))⟩,(up h 91 [92, 89, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(prev h 3 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 15 3 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 0 (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 22 7 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1ae35469893)) (.fork (leaf 0xde1ac3384f) (leaf 0x11161b268))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x17a2d44e895)) (.fork (leaf 0x16e2bc548a7) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1a625449883) (leaf 0x144e82286))) (.fork (.fork (leaf 0xb615429843) (leaf 0xe05b9370)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1f636c6585b)) (.fork (leaf 0x2022043f841) (leaf 0x12d653278))) (.fork (.fork (leaf 0xd214424809) (leaf 0x11f80e)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x6a054)) (.fork (leaf 0x17a2844e81d) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xfb5ef25c)) (leaf 0x1a631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1b235c63897)) (.fork (leaf 0xf21d439855) (leaf 0x11de34270))) (.fork (.fork (leaf 0x10ca17) (leaf 0xb4d62234)) (leaf 0x1d62ec558a3))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x112a23)) (.fork (leaf 0x1b22644a889) (leaf 0x15069928c))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0x12a824)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1e63ac71863)) (.fork (leaf 0x19a2744680d) (leaf 0x1408d0))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xd45a1246)) (leaf 0x17a2d4598a5))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x105e04406)) (leaf 0x1d6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 13 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 21 4 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(inc h 1 3 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 10 3 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 24 4 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1da3746684d)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0xee1cc1b833)) (.fork (leaf 0x1822844f821) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1f23a4728c9)) (.fork (leaf 0x15e27c4780f) (leaf 0x13d673282))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xd9dac248)) (leaf 0x17a2d44a835)))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1ee1dc39837) (leaf 0x13a844))) (.fork (.fork (leaf 0x18a15422843) (leaf 0xbbd702de)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x2023fc7d8df)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xf15db256)) (leaf 0x1822fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ba35469895)) (.fork (leaf 0x1021c436851) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1622bc568ab)) (leaf 0x1d22a452889))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x2023c4778d1)) (.fork (leaf 0x1aa2d44e895) (leaf 0x148689510))) (.fork (.fork (leaf 0xea1742a845) (leaf 0xe45c124e)) (leaf 0x1822e45b839)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1fa3746a89d)) (.fork (leaf 0x15224444809) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0xcad8e240)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x18620c21803)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14d86a))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xff5f725e)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 11 7 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(prev h 3 3 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 18 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(inc h 14 7 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(inc h 7 5 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 22 5 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1a233448851)) (.fork (leaf 0x1da1b42682d) (leaf 0x110619268))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1d638c5586b)) (.fork (leaf 0x1a228448889) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xdf5b736c)) (leaf 0x16e29c4b837)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c05c09006) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1021f43685d) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xd212423809) (leaf 0xc357f2fc)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x5b036)) (.fork (leaf 0x17a2844e88d) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xf95eb25a)) (leaf 0x3045f0bc1702c050040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xb2d5e2ba)) (leaf 0x1d62ec578ab))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1722644b889) (leaf 0x14685c))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xe9dcc252)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1d6394718c3)) (.fork (leaf 0x19a2744888d) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xd259d338)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x4207c0e81b)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x150870))) (.fork (.fork (leaf 0xee1bc33847) (leaf 0x131832)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 13 4 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [9, 15, 3, 27, 43, 75] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(prev h 5 4 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 20 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(prev h 0 6 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(inc h 16 4 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 9 6 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 35] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xe21b43584d) (leaf 0x10d613424))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xea1cc2a853)) (.fork (leaf 0x1c62cc51883) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1f63bc758e3)) (.fork (leaf 0x12223c46889) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xdcdb224a)) (leaf 0x17e2e45b8a7)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1b235c4c859)) (.fork (leaf 0xfa1ec3985b) (leaf 0x13b846))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xbfd782ee)) (leaf 0x1622bc4782f))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x5)) (.fork (leaf 0x1422744d895) (leaf 0x14a864))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xf55e3258)) (leaf 0x17e2ec4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ea3746a895)) (.fork (leaf 0xf61cc31833) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1ea3946a8c5)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x16e27c4b893) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xe6dc638a)) (leaf 0x1f62fc5e8bb)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1101df)) (.fork (leaf 0x19623c45883) (leaf 0x13f84e))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xced96242)) (leaf 0x3603c0600b115c2a048030))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xda1341680d)) (.fork (leaf 0x13e26c4b88f) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x2c4388350660c818c21022) (leaf 0x1025fd260)) (leaf 0x1111c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 12 6 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(prev h 4 4 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 19 6 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 15 5 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(inc h 8 6 (by decide))⟩,(low h 88 [87, 84, 96, 72, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(inc h 23 4 (by decide))⟩,(bitC h 34 1 2 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1b635c69893)) (.fork (leaf 0x1de1bc3584f) (leaf 0x13583a))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1111a7) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1da3946686d)) (.fork (leaf 0x13a2644a893) (leaf 0x145e84286))) (.fork (.fork (leaf 0xe615429843) (leaf 0x12789e)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x14622c41803) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xc758723e)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x610a212422843084)) (.fork (leaf 0x1ba2744a81d) (leaf 0x14c868))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xfc5f13e0)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xea1cc2a835) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x9611421803) (leaf 0xb6d66234)) (leaf 0x17a2c45688d))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xeddd4254)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x10e18d) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xd5da4346)) (leaf 0x17a2e45a8a5))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x15a29416825)) (.fork (leaf 0x1c22844f89d) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xe21a433849) (leaf 0x1328b4)) (leaf 0x1a2334658c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 6 5 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(prev h 21 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(inc h 1 7 (by decide))⟩,(up h 86 [88, 94, 70] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 17 5 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(prev h 10 6 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 102 [101, 104, 98] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ba3346584d)) (.fork (leaf 0xf21a433849) (leaf 0x10960b414))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xee19c1b827)) (.fork (leaf 0x1c22844f899) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x13e2444788b) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x124898)) (leaf 0x1722d452835)))) (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xf21dc39867) (leaf 0x12163b272))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xb8569236)) (leaf 0x17a2b45282d))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1f63ac5d87b)) (.fork (leaf 0x17627c4e89b) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xeedd63aa)) (leaf 0x3783f0600bd1682b04e03c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1e635c69853)) (.fork (leaf 0x1de1bc3384f) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1f636c5d89b)) (leaf 0x1622a453889))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1aa2d44a893) (leaf 0x146685508))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xe2dbe37a)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1c23746a8cd)) (.fork (leaf 0x18624c41803) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xc8589310)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x10915f) (leaf 0x12f82e)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 2 3 (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 125 [117, 93, 61] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 17 7 (by decide))⟩,(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 14 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 6 7 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(pinD h 22 0 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1a233464851)) (.fork (leaf 0xfa1b43582d) (leaf 0x10e615266))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xee1cc33863)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1a224447889) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xdd5b3364)) (leaf 0x1ee2e45b837)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1b235464859)) (.fork (leaf 0xf61cc3585b) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xc157b2f4)) (leaf 0x1de2bc5382f))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x87)) (.fork (leaf 0x1ba2744d88d) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x12d8aa)) (leaf 0x2023045e8b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xe618c29833) (leaf 0x13783e))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1da3ac728e3)) (leaf 0x1d62ec568ab))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14c691520))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xe7dc8250)) (leaf 0x1f62f45d89b)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x2023846f8d9)) (.fork (leaf 0x19a2444688b) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x122894)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x7a0d40e815)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14f86e))) (.fork (.fork (leaf 0xd219c31847) (leaf 0x102dfe3fa)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 12 7 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 4 7 (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 15 7 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(prev h 23 5 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x10a169) (leaf 0x1338b6))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x20230440841)) (.fork (leaf 0x14227448821) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1d239464869)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xdb5af24a)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1c23646b859)) (.fork (leaf 0x106a0b) (leaf 0x125643274))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0xbd5732e4)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x2023f478881)) (.fork (leaf 0x17627c4d88b) (leaf 0x1498e2))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x12c828)) (leaf 0x17e2ec5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1ea35469855)) (.fork (leaf 0xee1d439853) (leaf 0x13683c))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1722dc5a8b3)) (leaf 0x1d22e454889))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x2023c4688b1)) (.fork (leaf 0x13e2644b893) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x1288a0)) (leaf 0x1f22e45b899)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1c237c6b89f)) (.fork (leaf 0x19226444809) (leaf 0x133e604be))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x121812)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0x2602c03803105c0b014010) (leaf 0x15222414809)) (.fork (leaf 0x14227c4d897) (leaf 0x168eca592))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xffdf83ee)) (leaf 0x1ca35462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(bitC h 51 0 4 (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 12 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(prev h 3 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 22, 20, 8, 56, 88] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 22 6 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xe21bc3384f) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x16e2a4538a3) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1e23b4758cd)) (.fork (leaf 0x13625449883) (leaf 0x144681286))) (.fork (.fork (leaf 0x109151) (leaf 0xe05b924c)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1be36c4d85b)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xd212422809) (leaf 0xc4d82302)) (leaf 0x3b85f0b015e2a85308e))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x6704e)) (.fork (leaf 0x1ba2f45089d) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xfadee25c)) (leaf 0x19631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x1388c0))) (.fork (.fork (leaf 0x10813f) (leaf 0xb4561234)) (leaf 0x1d62bc5582b))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1722644a889) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xeb5cf252)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1e6394718a3)) (.fork (leaf 0x15a2744680d) (leaf 0x140850))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x123896)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0xbe16c0f81b)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x105e04262)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(bitC h 39 0 4 (by decide)),(inc h 13 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 5 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 21 3 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(inc h 1 2 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(inc h 16 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 24 4 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x19a3144684d)) (.fork (leaf 0x1d21a433829) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xea1cc1a833)) (.fork (leaf 0x14227c48821) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1e23a472869)) (.fork (leaf 0x13e23c4580f) (leaf 0x1418d2))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xd95ab248)) (leaf 0x17a2d452835)))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1ee1dc39867) (leaf 0x12363f272))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xba56d236)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x1762744d88b) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xf0dda256)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x1021c436869) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x17e2dc578a7)) (leaf 0x1722a452889))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x2023c4778e9)) (.fork (leaf 0x1aa2d44c895) (leaf 0x148689288))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xe3dc037e)) (leaf 0x1822e45b899)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ba3546685d)) (.fork (leaf 0x13224444809) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xca58d240)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x14620c11803)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xfedf63ea)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 11 6 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 2 7 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 18 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(prev h 14 6 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 7 4 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 22 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1e234466851)) (.fork (leaf 0xfa1b42682d) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x2023fc4087f)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1d638c6586b)) (.fork (leaf 0x16228448889) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xdf5b724c)) (leaf 0x1ee2dc59837)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1f63746d85b)) (.fork (leaf 0x104a07) (leaf 0x13c848))) (.fork (.fork (leaf 0xa212423809) (leaf 0xc357f23c)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x5702e)) (.fork (leaf 0x1422744a81d) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xf8dea25a)) (leaf 0x2023045c8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xb255d2b8)) (leaf 0x1762bc5588b))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ea3545a875)) (.fork (leaf 0x1422644b889) (leaf 0x14d693524))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0xe95cb252)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1e63ac728e3)) (.fork (leaf 0x15a2744888d) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xd1d9c336)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x13e25c0f817)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xde19c31827) (leaf 0x103e003fe)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 13 4 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 5 4 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 20 6 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(prev h 0 5 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(inc h 16 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(prev h 9 5 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(prev h 23 7 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x10d613266))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0xba16c2a853)) (.fork (leaf 0x1c629c51883) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1f63b47586b)) (.fork (leaf 0x11318f) (leaf 0x142854))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xdc5b1360)) (leaf 0x1722dc59837)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1f23646b859)) (.fork (leaf 0xfa1ec3986b) (leaf 0x126e46274))) (.fork (.fork (leaf 0x10c145) (leaf 0xbf57723a)) (leaf 0x1de2c45788f))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x20238460881)) (.fork (leaf 0x11419b) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xf4de2258)) (leaf 0x17e2ec5783f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ea3646a895)) (.fork (leaf 0xee1cc29833) (leaf 0x11762744c))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1da394668c5)) (leaf 0x1d62bc568ab))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1458da))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xe6dc6250)) (leaf 0x17e2f45d8b3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x3bc3f8700df1b43384f05e)) (.fork (leaf 0x13623c45883) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xce595242)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x13a2340e80d)) (.fork (leaf 0x1be2844f81f) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x101dfc260)) (leaf 0x1101c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 12 5 (by decide))⟩,(up h 91 [92, 89, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(inc h 4 3 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(bitC h 12 1 3 (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 19 5 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 15 5 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(low h 111 [112, 109, 103, 127, 79, 47] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(inc h 8 5 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 23 3 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xde1ac2782f) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1be35c4f897)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1da394668ad)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x145683504))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x12781e)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x12622c41803) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xc6d8623e)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x2102202402803004)) (.fork (leaf 0x17a2744a81d) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xfbdf03de)) (leaf 0x1c634c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0xfa1d439835) (leaf 0x11f637270))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xb6565234)) (leaf 0x1622b45288d))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1b22e44c889) (leaf 0x1478de))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xed5d3254)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xd5da4246)) (leaf 0x1ea2d459835))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x7a0d416825)) (.fork (leaf 0x1822844f89d) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x107607262)) (leaf 0x1d63346584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 6 4 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(prev h 21 5 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 1 6 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 17 4 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 10 6 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 24 7 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ba344668c5)) (.fork (leaf 0x1d21e434867) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1622b41882d)) (.fork (leaf 0x1822844f891) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1e23a4728c9)) (.fork (leaf 0x15e27c4888f) (leaf 0x13be704de))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xd85a9248)) (leaf 0x1ea2e45a835)))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xfe1dc39867) (leaf 0x12263d272))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xb956b236)) (leaf 0x17a2b44682d))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x110a1f)) (.fork (leaf 0x13e2744d81b) (leaf 0x1488e0))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x12b8a6)) (leaf 0x1141bd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x10f1d3)) (.fork (leaf 0x108a0f) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1da394568a5)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1121ef)) (.fork (leaf 0x16a2744c895) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xe35bf37c)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x10ea1b) (leaf 0x13e84c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x120890)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x11620c05803)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1021842c821) (leaf 0xfe5f525e)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 11 4 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(inc h 2 5 (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(pinD h 18 1 (by decide))⟩,(bitC h 29 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(bitC h 40 1 1 (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(prev h 14 5 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(conC h 6 (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 22 3 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1c234466851)) (.fork (leaf 0x1da1b43584d) (leaf 0x134838))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x2023e440879)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1f63ac718cb)) (.fork (leaf 0x16224446889) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x12689c)) (leaf 0x1ee2dc598a7)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1b23544c859)) (.fork (leaf 0x1f61ec3585b) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x11e88c)) (leaf 0x1de2bc4782f))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x4f01e)) (.fork (leaf 0x17a2744d81d) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xf7de825a)) (leaf 0x2023045e8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xb155b2b4)) (leaf 0x1762bc558a3))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x129822)) (leaf 0x1f62fc5d89b)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x2023846f8a1)) (.fork (leaf 0x19a2744688b) (leaf 0x13766727e))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xd159b244)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x7a0e41a833) (leaf 0x13a2540e815)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xde1a433827) (leaf 0x1035ff3fc)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 20 4 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(prev h 0 3 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(inc h 9 4 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 30] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(prev h 23 6 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1d61ac3184b) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0xba16c2684b)) (.fork (leaf 0x16629451883) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1f63bc768eb)) (.fork (leaf 0x11018f) (leaf 0x13f677282))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xdbdb035e)) (leaf 0x1722dc59897)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1b235c64859)) (.fork (leaf 0x1021e43a869) (leaf 0x125e44274))) (.fork (.fork (leaf 0x105145) (leaf 0x11d80a)) (leaf 0x1622bc5388f))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x2023e460881)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xf3de0258)) (leaf 0x1fe2fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1ba3646a895)) (.fork (leaf 0xf61dc39833) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1f63cc5d8b3)) (leaf 0x1762bc568ab))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1f63d479873)) (.fork (leaf 0x16e27c4c897) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xe65c5250)) (leaf 0x1f22e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x11e23445883) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xba14426845) (leaf 0xcd593242)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1be2844f89b) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x130830)) (leaf 0x1ae31c61847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 12 4 (by decide))⟩,(up h 91 [92, 89, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(pinD h 4 0 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 19 3 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 15 4 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(inc h 8 3 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ae35469853)) (.fork (leaf 0xde1ac3382f) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1ba3544e895)) (.fork (leaf 0x16e2bc538a3) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1da3ac728ad)) (.fork (leaf 0x13625c49883) (leaf 0x144e82502))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xe0dba24c)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1f636c4d85b)) (.fork (leaf 0x2022043e861) (leaf 0x12de54278))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x11f88e)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x73066)) (.fork (leaf 0x17a2744a88d) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xfb5ef3dc)) (leaf 0x1c631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ee3646b897)) (.fork (leaf 0xf21d439835) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xb5563234)) (leaf 0x1d62ec5588b))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1722844c889) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x12a8a4)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1d2394628a5)) (.fork (leaf 0x19a2b44680d) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xd4da2246)) (leaf 0x16a2cc52895))) (.fork (.fork (.fork (leaf 0xea0f41a825) (leaf 0x1422741081d)) (.fork (leaf 0x14227c4e899) (leaf 0x1518f2))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x106605262)) (leaf 0x1d636c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 13 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 64 [62, 48, 128] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(prev h 21 4 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(inc h 1 4 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 10 4 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 58] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 24 5 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ba3344684d)) (.fork (leaf 0x102169) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1722d41c835)) (.fork (leaf 0x1c22844f821) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1f23a4728a9)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x13de74282))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x12581a)) (leaf 0x1ea2f45a835)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1b235c6a899)) (.fork (leaf 0xfe1dc33837) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xbc5712e0)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x2023fc60881)) (.fork (leaf 0x1762744d81b) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xf1ddc256)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ba35469855)) (.fork (leaf 0x1021c434851) (leaf 0x11562326a))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x17a2ec568ab)) (leaf 0x1722c454889))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x2023c4748d1)) (.fork (leaf 0x1aa2744a815) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xe45c1380)) (leaf 0x1f22e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ba3544e85d)) (.fork (leaf 0x19224444809) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xcb58f240)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x12222408809)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xff5f73ec)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(prev h 3 4 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 18 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(prev h 14 7 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 7 6 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 22 5 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0x110619430))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1a22c448889) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0xdfdb824c)) (leaf 0x1ee2dc53837)))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1be36c6585b)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x12be50278))) (.fork (.fork (leaf 0xa212422809) (leaf 0xc3d802fe)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x5d03a)) (.fork (leaf 0x1ba2844e88d) (leaf 0x160eba296))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x12e82c)) (leaf 0x18e31461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1be3646b8c7)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0xb355f2bc)) (leaf 0x1762bc5582b))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1b22644b889) (leaf 0x1468dc))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0xea5cd252)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1d6394718a3)) (.fork (leaf 0x19a2b44888d) (leaf 0x13866927e))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xd2d9e33a)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0xba16c0e81b)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1508f0))) (.fork (.fork (leaf 0xee19c23827) (leaf 0x1318b2)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(inc h 13 5 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 5 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(prev h 0 7 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(inc h 16 5 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 9 7 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 19] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1c2344668c9)) (.fork (leaf 0xe21b43582d) (leaf 0x10de14266))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xf61cc2d853)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1de3ac7186b)) (.fork (leaf 0x14224447889) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xc214427849) (leaf 0xdcdb2362)) (leaf 0x1ee2e45b8a7)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1c23646a899)) (.fork (leaf 0xfe1ec3985b) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xce12423843) (leaf 0xc05792f0)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x85)) (.fork (leaf 0x13a26c4a88d) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xf5de4258)) (leaf 0x17e2dc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ea35462895)) (.fork (leaf 0x1e61ec39863) (leaf 0x11862926c))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1da3ac668cb)) (leaf 0x1d62b4558a3))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ae27c4b893) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xe75c7250)) (leaf 0x17a2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1141df)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xcf597242)) (leaf 0x10e1b1))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x13e26c4781f) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x10a163) (leaf 0x1025fd3f8)) (leaf 0x1181c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(prev h 12 6 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(prev h 4 5 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 19 7 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 15 6 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(inc h 8 7 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(bitC h 48 0 4 (by decide)),(prev h 23 4 (by decide))⟩,(bitC h 34 1 5 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1e635c698c3)) (.fork (leaf 0xfe1bc3384f) (leaf 0x1358ba))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x14227c4e89b)) (.fork (leaf 0x1171a7) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1da3945686d)) (.fork (leaf 0x1aa2644a893) (leaf 0x145e84506))) (.fork (.fork (leaf 0xe615429813) (leaf 0xe25bd24e)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ba36c6689d)) (.fork (leaf 0x18622c41803) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xb613425843) (leaf 0xc758730c)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x2402803004003004)) (.fork (leaf 0x17a2744681d) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0xfcdf225c)) (leaf 0x19a324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1ea1d439835) (leaf 0x139842))) (.fork (.fork (leaf 0xa611421803) (leaf 0x11b806)) (leaf 0x1da2c45688d))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1f63cc758bb)) (.fork (leaf 0x13e2744d893) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xee5d5254)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x10f18d) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xd65a5348)) (leaf 0x17a2e45a895))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x7e0dc17827)) (.fork (leaf 0x14227c4e821) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xe21a433829) (leaf 0x108e0a264)) (leaf 0x1ba344668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(bitC h 18 1 5 (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 14 3 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 6 5 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(inc h 21 7 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 17 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(prev h 10 7 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 25 3 (by decide))⟩,(up h 102 [101, 104, 110] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (ReplayFast.packedGroup 6 0x76408942cf883a10844e142c787b60f6408942bd93660c4446c89a6818f26d44338a5d10d101864d385ed018e17a202cc9b700b201841fb42b5845e045a104c20513c60822159c6a913550ac63578a330d590abe44e889702310ab618589b285572f745f942a9984e08cc614429d910e28ec440429b935e195c3b5429790d626d2149c887147a2212148cded026e37ba146ca5712b50a262b289a68507345c69642819b0a04d46c3427b9c1a09ea13fca1d08dd09f639d89ac827304e470b427b8272385213bc4711416119a13ac5ef146617c2136c9a90d1a039c345426b936610d4186426988fa11b209cce110272384a057c0af134d098e4208262815f17a451f85ea8033006405742658c6e0452131c83f0229035606a8118821304244da42619366098450a830a84c30c3c4d9410590fa0414441425782be0fc211ec3cd047712242334239891a25cc4d64229911608a211bc39906fe08d61a083430225042608488670453223c08c42278912122c39b421f941e1c4a10cc96b12c611ba10bc831106a0452084c9b510c60424433421586720cd40894213867e0cf40894211862a0c6c08b420f9c5e38fa0b3c167191508060b38c8883ff059c64341fd82ce32120fdc167190505060a08b9e83f305045ce41ed82822e6a0f5c141173107a60a08b9682a7054c5c841e782a62e3a0e8c153171907360a98b8a8397054c5c4416182c22dca0e4c16116e1070e0b08b6e837f05845b641b582c22daa0d9c00b16c506c60bb8b0a835f05dc58441ab82ee2c1a0d3c177160906960aa8ae882d305a456c41a382d22b5a0b5c16b159506160b58ac8829f2aec0c2814f1559067e0c28aa8833b268c2874191933e13e20c7c99d052501b64d0806c831b0e441bf418b886a26da0c0c6b50c521a420b6c6070c1227120b3cc7f000232020b2c1a71355058e4d48691145a1a3a0b0cb67023e2da20a9cb85170e05360a68639135a058c4db414d935605844db414b96ea27f45bb41419726048c5ca413d96a62d444fb8b268017002c5a68b3a8017062c0a58177161a05bc57f816d15de05a456f8167028205340a98165027a002c71e8e3b14dd002e0058a7c827b04f4545416582ca2a520a9c153154505360a68ab282830504561416782ce2b420a5c17702de05540b4816b16422c8c5888b0b15f62bf45798aeb15b22b2c0c0814f02962aac5568aa7153602d454c418195762adc0c0418b82ee05bc0aa8b3716722c9c0c38b1d16162bf45748ae113ce2b8a0c3cb27161e27c45884185830a2a5c08d8a98830b052c54d41818bba269a0bbcb0102422c0a0b7c15502da2bb20aac16f02ee05540a7814b157a2afc55b8aab155a2a9c54d80b3153105de0b58acc82df05a456d416d82da05ac0b38ace82db05a456e416b958a000c563416995a6047456a4167828205545604141829a0504558414d82a60534550415382ca054c549416582ca059c71d8e3914d9059e0058a7a82cb04f454441558282053c5574141829a050454f414d82a60534548415382a6055471c8e3714d505560058a7882a704f4543414f8282052c54e4141829a0504547414d829a053c71b8e3514d1053e0058a76829b04f4542414b82822a340a5814d1c6638c4532414d801629ca0a5c13d150105060a0814b1c6a38cc533414b801629d20a0ca83027b268453f400b933a29c2004c0091456002a09dc0091452002a09cc009144e002a09bc009144a002a09ac0091442002a003c0091426002a002c00513aa001a091c00513a6001a090c00513a2001a001c005139e001a000c001139a000a08fc0011396000a08ec0011392000a08dc001138e000a08cc9a3133e270208bc9a1133a26fa08ac99f134626f2089c99d134226ea088c9890015043e4a8800a821b1fcc003410b8fda001a084c7eb000d041e3f38006820b1f9400341038fc2001a080c7af000503fe329800681fb194400340fb8c9e001a07cc64d000d03de325800681cf192400340e58c8e001a071c645000d0386321800681bf190400340d58af2001a069c577000d032e2b88006819315b400340c78ad6001a062c569000d03062958006817f149c00340bd8a4a001a05dc521000d02e628f8006816f147400340b589b2000a059c4d7000502c600384d3000902ae00384cf000902a600384cd0009029e00384cb0009029600184c50001028e00184bf0001028600184bd0001026e00184bb0001025e00484b50015025625880088123125c004408f889e0022045c44b001102262248008810f0f240044085878e0022041c2b5000901fe159800480fb0ac4002407b855e001203cc2ad000901de154800480eb0a0c000407385020002034c27d0001019e13d800080cb09dc004406182da001202fc1690009016e0b3800480b305940024057827a000202ac1350001014e0608004809f02f4002404b81760012023c0b7000900fe05a8004807b02cc002403b8162001201cc08b000100d604480008067020c000403180fe0012017c07d000900b603a8004805701cc002402980620002013c02d000100960028025000d008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x308c61c4439984a30ea218cbfb1819002e0058bea83f3002c5f441e79682072a0a7c1e7029e2c5a0f3cb131659002670c80088393386470e416982d22f4a0cfc16917a1002e0b4800b17a905ae0cf8bb882d310c40e481f903ce05ac0b48b808863067c5de442f833e2eea004ce1b001104e67078138860b37f418243619bf20d82148cdd7052110666ea829085ff374c17f430f9ba20bfa100cd77040107fe6ba81fe850335cc140830f1afd0a061408d8a882f352420acd330823347c202cd0d080733dc1a6cce106270b3466541ed993607b20f5cc9903d5074664b81d08603324c0e642cd83f60b341898c9106023282189c313195d0b361668cbc82cf31840b341bf98be06fa0d3cc5d034d0c9e62c81a283f710040fd832718ae0d346334327864e31d2200cc4107ff30ac1fecc1507f72ffc1fccbf106572f6c181cbc703d306d45d941cb96ae06120dac30b060607a40e58b7916aa06d2181c30317490c2e59f820f96262ca204fcaa7013d06c6552809e8013083c00481b11c4900260048e2c841f083c18581b11c450c2e0048e2a85230a446f5830b1bc10a461488df485ff0bfc6f4830b1bbd0bfe1488df2840308041878d8284030a046c741ff83fe0c3c6c041ff850236320fec1fd061e35f20fec2811b1107b60f681fd060232a20fec313196d07b61668cc483d707ac0f68301194d07b61898cb483d70b3466141d183a207ac1808ca483d70c4c65941d1859a33020e6c1cd03a20c0465141d1862632c20e6c2cd197d059e0b381cd069a31ba0e6c32718f906fe10081bf069a31b20dfc32718f5069e0ff81a7069a31aa0d3c32718f1068e0fe81a3069a31a20d1c32718ed067e0cf81ed02d62df40e8419f86062ea20c2c18503d607340df8b7a830b0c0c5d3409f834e0bfc04f81a3030a067c195439b9ade0e6c6b643f791b2269a09fc11f02fa056409f408d823a024c04642f793521ae417b43f5935224dc3188690830306044d4423d847a26e21f9c6c3038e2d4c5a88605069e04a21f8c9b908de287c23540c38242030a1f7c6ab13550fb635889aa87d711bc4dc43e988ce26e21f3c47113710f961f889b687c71ce44d643e18e6a26b21e5c73713590f2639989ac878f1abc4d543bf8d2626a21abc357136904ee09d84ae877b04842be43bb90d226d21dcc865136902b614489a101590a160008284876f047c09f435986b226d209ac13507950bbe17789b0806f046c01b41ad835a26aa1dac3f3136d0ec61fd89b687570fe44db43a787ee26da0d4c1a91355066e0cd89a8832f065c4d44081800602020c9c193135106660cc89a88747047c30f4221844226b2111c223135909e60038278844b08944d64309861226ca17ac2f513610bce17989b085e30bc44d843a18d1e26a21cfc68913510e4e34889a887171a2c4d44311862226ca183c30713650e2623489b886fb17bc4d34373823a14ea1b7c5f3134d0db62f489a686d717c44d343698bd6269a0e1c76b135d06ae2f689a680a301444d8416b838606ac5ad8b5d027a2cec5a08b2b02d62c3c0688b10835706ac59d43679a8a0abc6a34195832a26a21b1cbd70d7a2f62195c32b157106ae0d58b44860b0c147034361860a381204fc09f15c90bfe17f8af486bf378c6f28443136d0d764d982a708820af21adc39913610c76679831d19e90d56613874718510d4e6a288911a8d0d464d587990a0e1ac21a7c6c9039e04640028116869b31940d78c62869730d461b8c271852306c5088c1286931cc44d6434786fa27bc1c3433f887a26ca19cc15f07f10cce0ae815b135a1e4c4d543318706285c1be432f911a22244e2432d906620dc11dc23b137103ce07989d901dd0c364d6822b044909de1c583af070d06ce21d8175083506be4d7879d134d06961db89a7030f158c2f4417784ee26e20b7c141041105861b08891136905562868153861a26ca0a5c3f5136d05263388669022905060a486311351035e679832d19e9002e0a5832f0282054c0b48b8302c206bc0d2800b02aa05bc0bb8b6316ca061c0d98b0f16a22b8406b41b395d22bf40d98b1116a62bcc2e989a683672c2c57c8b09163e2ccc59d8b48834b069458c81b3027a2cba0d7c1b3027a06bc5998b4b00162d92197c3031759052e5e08bbf065e2ebc0a58bb0865f05a45bf81e703f207261818baa82d3072419781ab169605a40d78b34865f2d840d58b45167506ae0b48b31165e061c0b5c14f162905a60a781a51635053e0d5832f066205a40b5832b029d0cc604f8ae6865f0bfc57b432b93660cac4d38ab70a1a2ad2195c9ab156e01ac55a432798e2001c63943139956001465642cd936632e41668cba861f269c6bc88d91af50c2e4d8830b1bb224fc6ed430b935237642168dda860b380c16a8e008363387c09d8e208013389c0048e28835f069458f81b105fe05bc57d41a5835e0c1404f81a4860b0bfc57c409f95c2027c5714303974226bc33c8ba2860326cc64f8c9d054e26da10ec21d13590936613824d18510bfe578828915e50bde27586928207041c08188f885db049408b42eb9b7a10046df42e791fe297448040e193560acc07086aa85cb11b44dc42e3934e165416fc7990bd10b7647688ef02290b6e34689a885af0014489840c85ab258423f89b885a7269c2f6806105a317e408c41d983ae) (ReplayFast.packedGroup 6 0xad22abc04d04a603a22aac33708fa11ca03cc3e500f20eaa2a9c9ab0d6a18d41e345519282250c197454f937212240ed83f08a8f26b426f80e301a90cf641c883d02290ade19e828b056e13721a5cc370696304460d427584ea269a2a2c1b1098a0462203c40713850a9e15389b68a7f354c6e28d651b6a07fc29ec5271b4914be4d481790a5d14ee0ae814a8a7326dc21b83e48a6f26dc21b83aa881310244db447f82fa11fa29ac14111f10a3e14789b086931e541a4452f93521094297453389ce000c08b453191fa291c481452f809a0652101c14504a6080a296c7d707c90ca619489c2876f012408b42ef8cae0e4a0e7c9b1009a10a417741c797ae2f640e381cf022d0b462fb82d080bf080c02f820682a3050c0a883b68a2326a43178937071501ae03589b2854f0a9c4d944ad827a2cea236c47d06ad0a5e4da829707710d7e1af8db708da144425644f58b06070a22bc35f09590e6e1cd845683fb13d41cd81fc85030e6c140442f89e610ba180c4b90601068e27984b9013e068c67441d1897207421e0c4f3013e0f0462441eb897207aa222c4b90889067e279819e82d713cc0b541b5813e13cc0da416989e605a2200c09f09e612e420043f989e6027c1fc432b89e6027c19541cd813e13cc25c81cd1a1d0c4e04f84f3062514ae04f84f30782310a0f4c4f3013e07a20e5c4f3013e072a09ec4f3013e04f2181c4f3013e0c0c60e4431801610c220cc35f08310a461af829085ff0d7c17f430f86be0c3a230c4f508c1116627a845883ff0e6c0ff4201873635ac100452989ea365a293c4f51b3114960af82248a470aa461a451d934e02ac28382d285ef26a417b84eb0d721472290c503026a270a28fc43702b605921dfc9a9077e147652382da8a370e6402180ea8a33309c1258c288a2f26c418d804905e50b0e15f82c3022514560a0862f0415144e0938125059d14466e38dad1b61143e4d484e50efe0e2a285cdbd09ce36fa282c09f09e6072c15581e906c62f12281c3170632270a280c21105420c42078c0ed13c603c227ec099045e082a27dc31d19ce331c66844f9894a26e44bf89ae89e3102c4db435d86ba26da0fcc7c711f5002e27981f909f22f0c27b84f1001513e60cf800a89ef06f45d744f59b220f5c6c944f396ea05045bb435f86be26ca25cc4b913610e6e1cd89b089e305ac0b440ef807a00ec07744ef886a106a276c363176113a621a83e489cf2454489811889c725bc4b983e689c302ec0608368816b02d4059836c89bf0df405c836c8943041c2504297946e0a5a26ec2a3050901160228036815f269c2b180ae89b7180c30089c489b326ac35a863507d90c8e191811689af1ad408c40cb819603141b441c597ae07145ec41b1984e1d44614418586c62f14166414f9a4a34e46a7413d829e04f40c2409f8362014404f44d599a2339a269cbd70da22f62268cdbd122a36fa0decbd7037a2f620a5c9b7029628541d544cf911e156444144cd9b4236c2265cbd70d922f62264cc1b098f2ff460244c5984e1d5461440e38796038c1a444c385960b1408944c197ae1b0c5ec44bf96a62d44097c129025e045a25ecd29097734f46a944b9991a0a3c64744b780c60102152c2a5050912d605e80b706d112ce114888289630e541bf40bf871602fc1c944af9b6a37120b0c161022d12b620c830f02720d840e4827b001112ae3a1811887070e0c50c837e8953301460d44a1821a221206ac9a70ac6220c08280d506f903e647d80f912050f8e4d686350e820f8a24cc36f147606aa24bc47d071112563b9829a892703340678112851f1f4c14789b4891f26c4212804d05dd088611089ff044504ce06680cf08dd04c60998131138512360bc81128917198432e8114890b19ec33f88fa87af23d44dc83d7136d12060a2847f82b60eda049c0cd012507660a28171076d032606480d306f9042e480810b11f504fe08981d9027d111e16080cf088d11c61458284808301040678173006d078e0f281e30225024e129809301d511be1ea83d30225064e0c98a050329111e021817f006d105e2c88372882b23c447981148823367c6d741fd9b2a35c40fe440f9a963572202cd211a69100e67c8d0e8803068c67143ff999a338a193cccd19d10c06193830087fb30b462143fb985a31221fcc303182d0f166008c168787300460e41e983d22fca0dac1b5179d0d365da8bce862706d45e442cd976a2f220fdc1fb082e357a0fdc1fb082a35320fdc1fb082234da0fdc1fb080a348a0fdc1cd080634420e6c1cd069a33ea0e6c1a3062633920d1c2cd034607340fd8c94859b0b3466741a38786068c2008c5a87870f041ff8c4487830cac1fe8c2e86570c0c1fd8c1886070c0c1fc8c02860707a41958bf483d3072c1818bde839706d40f48bca836b072c0da8bb6869f0fdc1e0430b8d86071c1a74305930e145a14cc3c50785083e1e2829880e3111c03841e78952103a0eac4a903a9053e0a781e6830b053c5a0818506162d620e5c14f0396083c5a1429185220c1220cc419060911b66dd8dca88d736e46e544699b763722233cdb91b9111866cd8daa88b3366c6d444579ad2080222acd411ab111466a18d56889f35046ab444d9a2e34ba225ccef1a0911266788d06888b07b466c4167989e059a221cc5102cd10fe6128c38887b))) (q (q (ReplayFast.packedGroup 6 0x18160028596829f176c0a78220808706dc02141fb83f636d2301c5e307f9168666489b11366337c18e85a08c030ae44d945fb976226a44d58bc5037a17aa2facce70bdd17ce29f82a918610fce155833b07e62f5a186c9ad04be0c322f8cc4b037d13c66de84f11b7d0e5e24e839704a915165f085d68997132c2a2430b86162f622f7ccfd0bb517b60918596880730c420145eb859a0aaa2f4c1df03c2044a201cce7188e069c66842519aa615b42bb8250840f340422785d50ada34a42338d3d0805081610289fb040d179e1558c068bcb0a2402745e385560f122e1c53f18620aac28c81c68503170c14045e199a6339a2efc22119a2353c2eecce71a72172e67e85db1a49157612380050a8914fe603855c880714fc20145c7834e301c623855d9822157460d85ca895f34e42b54427988e069a1d6c2ab180e306a17ac2f5136101b6035806c85e726c415c84610a060bca12ac255084d0bd617a89dd05e50946233853d095e100a0cbcdbd0b9e36fa021c251032d00de021803684b309641d684268abf16842024279849e09e220bc1150803157c20b41cd8802073414085c5863a331a2dbc47707d516861ff82808adf0fdc46a834686e71bc41b944eb93521ae427582da8a1b2f0c28689aa8ac319a431b856e86e715841b9450d86261432063c2290a92031a28ec97f135d143615584ed0675091e613824718511416168851d0a0e030651d836e817302e406083ee892f26e419b849686c3048408c427b86c209ea1afc5c703f616841af433b8b8a16dc286409f867616dc2e2809e88af17142db85048807171c22b42818676100a0d1c5c50b6e0a040d143c18b6e17141e0444d86761132141c33b050506d62db81b4880316dc2e2840087f316dc2e283f8865716dc2e2832a862716dc189452b8b6e171429541e98b6e17140f441cb8b6e072a09ec5b702790aae2e282aa860717142db830288631714218400b8b8a002c5fd8c0e8273171c09c427b8b8e09ea2edc33b1a2517662e28bf88baf17145fb45d5867634522e9c9b907ce28341c444ab8e8212aa247c9b10732123a0e6c5c5067616dc66f81cc8ba30aa460845cf89e2048427345cd828223f453185348b9730cc5fe83c48b93090c4e143fb87f6069a2e3c9b71c121244705433b9a120cec68488371a150cee4da833b1a150d2e610834a848f092c12381168b8b2fb40ee8bee8a4726b46098c1f0a4507764d786f303ba26b223acdb11a9e11d2246c53d1b6905ee0bd848c8b870ffc2dfc3fd060116f612984fc8b772d4c5a8860f0c1a2712256c4ad0b6f2c3c0688b108b47301c60d85a28b6714a467545af8dce1ba408a45ad8422090428145ab845221c443b84de874719d41d145a982fa05fc11a438f875e0e3c1c0417982f605e411a454f93720f342a74461871a118223cc1a71862311a23ac2211b41069e14081a6813f0a0404f430185020c020dfc281037d110e140844282cf0a040b34401850210020e6c281039910b621689b0837711d423c81ba827711e409d4033806600d410e456f91de15ba263cc3506960d5426344f1881213c408b45a786460b9a2d2cbd70db22f622d1c2a9186116866ce8da08a6713c42994567817e159c1c940c5911e0314442442788f604ea191c4271361035e6798cf501ae0c8a19fc3ed078e01ac19f83068b3f1dbc3bd89c48b3b001408c4533881214ca274c9b7046210d402dc05b076112e64da888b097108c627489b6845708c411589c284af26dc2208256885b10b449b89a88503315412d8c5282d30a040b4859b179905a60b48be48b372f5c5ec8bc514122f0a2ccc3370961165e302860b0231163e2b18546853f158c26f4285853e0a122c6c9a90ee6144212bc9b70912095a2a0c5910b2604520ddc1bb036e270a1b9c54106e5162e43e8a6110fd00be023804b0076030a015c02b005e06a22c3cbb1069a26a45f08be3037a2f0c1664459857211622c2c7950b060df22c0c9a90d6a18ac1c9457f815e149e46a84f387ee0e02035c06b134d12e63e6829688c30e5c4e1445987220e1a21fcc27048e30a221cc43f0872309c6148c1f18262844608439b85aa25742a741fd873607f2100c20103f907461008458834f069c0e8419f833e2f92140c16917cd07f6293846083f7149c6d341ed8502352c6b1409f83fa12e404f84f303f507ae0f584b903da336a2bac1eb19ad14a60f58cd485030a0429441ff9ace07fa248c973092226b20a4c2dd0291150e00a857489eb26bc3cc84f48a3b02a428e451f82fa147a24ac495135d105e3748543082d12060b88480867326dc2448338856f0f4c15b44079b7a36fc175840688ff0f4423f457d894a0b544ab82e4831f0a3c0c7434d885e0d322bdc9b9058e0e222bcc3cd136d15de6b281fe829304540a486370dc615ba2bac46f09b915ce41989b88ae326a427285108adf189c1d1456d87361162286c1cb03d20aac0de8bc286cb0d941a989b480d701ac28689aa807700ec01f820681e70264079456b9a9e08862948d610501014e4858dbe809f08844d6404b8096014c1034047808e013c10344d78d72135a2b4c6f10dde04522b3c0fd02310d966a283651a8d15960118021097d103e3ca89a68337103c0fe41999352066c4ee819887970f2c52583e08abb26b460883550ab7306c61842b5845a) (ReplayFast.packedGroup 6 0xe9c1d5815108a6121c113803b0a260264025824b0185083e4d685630f2a137c2a389b7047211fc0ad81410a6e173c2d3415182a201fe150811680cb19040bb892900ca12244db40658592190449b834707ee0ab40bb8239099e26c41cc837f01a2018c0d98663003226b43ca8563054a137c107858b136e077c3b086f100fe040403242ad8c820d140bb82ad135a12244db42cf8a1e0452156c9b1068a20d4418801900c90a961a3823707ee185c249417f8ace2402032c5630f2a19040bb8239059210ec12c839900c60d1c1bf83f707660344066858b0c8a0db415382a502a605fc08985e90632106c08f838905c2045423b82f30a1226dc0ad851f00ca06b2017c2b5005e045a115c36b14820da2096c2b5025a08aa0e0c1c1022d006600c897f13710a5602e82ac84932444485859e848b124c1c2420f87ee151a0fbc217082d05fe0bf8446831f0924122811682fb0f342db413583be1202064c18509ee1512056c3c907c229544d6405380a636f2046c1e10119006600c89a680ff01fc29882e705aa18ac1f881190922041203fc4a1023218ac2b3407387660e0200cc9810592128c4bf828f087601cc3ca8563136e0f34331893701920cdc1a18341068a16a420d807f07ee156c0c78295003226c41cc806303660b641748381046a0d7413080d103be11fc0a8806b00ba0dbc08b8129013205f40908141079a222c4488135015a0f3428181f104820fc424382ce815b030c056854f073607dc29a80e90ef2159a0bec29d04720fac16a81f7052e03a203fc43b136e0f3425182c9019216a420d834506820cdc49b866300e6158c3ca897f051e26c403181b3083a08d40ef815b08fe0544281814102fa0fe411c84890b16220c1538229074e03fc03f840d031e083c20943f987d614e429b82d5054e14d4149888f09cd05f625a84e1074103264db83cd1b5a260416484a300e6158c3ca8d9d06a634c46ad897f1bee10ec0bb834704721224243848307ee30442c58b3b054e04f42178169001626c418e82590732018c0d98383175e30f406880cd030a137c1b68c0b00ee054c21c8c1f19be0c6c16c8319098e065c123841b0262332422285f102fa112c294811319d60a2c6808d1b0bae113469e844f1aa615b42bb84670a7a36d46e28291001209ec17f8dc11b6236841108d4f1a7234942fa8cd1084e30c41fc8c1b08ae301459383bd17f901ee26f80c909cd01de03b807b02a501ce03989b0805f0264017407393020b24031864b094601cc1ed86428c9726b4031828f126e192c1a18341027e05044db839b125223ea325c4a3135a25fc0ed823d136d03fe07280ff0791192611c829c86db01ac1b6464784b61de4075425d8a52097210ec9ad0912057c10e4525935a1224292455b80ee01ec15e4421980a156c21341b3884a06ca12cc42104b106161a68545030a168a322c795030d111e0be811280c7018c2234643892608da320c4a512fe26e231fcc31037d0976675825c8c7b160c1de40ed809a0e64076463b8096045a31ccd01089918ce2df83550b590c2e26285190615132e5fe8c11135a168c25484ca8c63158c44145f59366337c18e85f48c5b08a4363832e88870b1422145dd99a217721f9c9a716760fca128c44f04a109f64d687930dc209f2304c1db0aa90f061fd8609034d02a605483c083ff353c0ff44bd8aea33aa12ecd01097904ee12e813a84fb26b431a874104f9123e4d882c1091d12ae37084ab0e2504e616a895d0711002609c800887c726bc3708793038509f613e8a3d07c518a607e88f88b2f2d4c2cb8b508c231afc36089c48173269c4d580b90c21189e24b8a2304d1188e5118388810f021c4e14621808208da27ac77509e9187e09e82cc8be734042eb45c3846a08ea134c33704d1132e2f985c318620aac00284ca8c27184c6924619809a0e64075413196a604c45a845b7890616da306cd9d082117565fe8c05078617ca2e4cd3f1aa516b65fe832b0b7e17441124589911e2212281c48308ee0fc211fc5ad047e140a1b9c58906e514ce6138c29049a1722185c30b17ad11d623a8dc089bb36f42998dbe87df141c1f74443868213720f5c44303d5059e0b381ea888b110c22241c982ce111209cc139039111362ea844c8bb3175469545d78baa34a20cfc19f0bb105a60b485d8837f31340df45a397c6175a1dec3bd135d16162c289a68a8700442a143dd87ae0f721cbc42b072d158630689ae8a7f1b8c2b041ab80d606bc0d5451f8a3e26aa0cec06b03390d7e1af853e87f3168c29f430187f20c0217ec4c30c310be617c82fd068d18165a98b510c0a12fa30ec337072a0e0a207c40f0c190d264d685630691186e6a98d311a7914ae3ca84de82e705cc0b88112844b14ac180403f843a00fc112460f98620fea1afc35f0b4514166988d388783269c0558504831b0cdc0c643bb8f820eea0d3c3c1034d0ef6370860e84a334f412842d18ab20ef2060c9a705a203041694619846a0d1a30bc2a50b150ff615583c287f30fe415483fc8c2b0cdc22c44bd8baa12f42bb45878b0e175a2edccff0bb5184e66885f486bf18246184045858601120a7cd5319ce15dc67e8201029e0d7a308c50706dd0fce15583f317b117b65a98b510bda12fa307c7750c1b29440e1460986aa304a1f9cbb107e626a2301c6030601)) (q (ReplayFast.packedGroup 6 0x26d2273c9a70a8214aa247c28f091d0a364dc883312de0a32272c9a70a121e641cf43f19b7a36fc489840917ae2f641f882f5032e26a436484e1837a26aa07ec0e701fa0b9a265c843137111ce23e84a3079a11ca1ffc5db19be0ffa224c4491369131e2df84c387e216942ae44b7936a11242f444b385962eba1d0c9b70546095a043c087074108ce16084a3083506a63a88233135905960d4816488bb26e4244864103b609a222cccdf136606c422585c50a5111261d2835687f726ac5e1836309550fce19785f0879f12242aa433b83c608ea199c33b07890ace0a6833305650f2e1e7816085fb26a427283be826b0f5409a42cd872a083a0d8c44919be33aa02bcbb11352269c59d813d0b0e0d3422c89af08ba17ec0d884b7167604f42c384590bf626bc5d889a909662c9c1f982cd178626cc16589b308ba17a400a84c3167604f42c385e91762116402b89af0bf612cc59383f3059a2f0c4d984c709ce19b44d381dd094a13840338257079506c65fe81db180a30f44d68c111836109c2658c31059a06c421f8bc30c0a0c0c59389a70b06076c4d681e10f3207741fd85610c8216d42b1827513660fdc16582fc89cf0d042f444e18a8626da263c9b3167604f45d8858708b217ec4d489af09662c9c1f982cd1786269c2c88593059617a400081488967269c3cc83c0893b18dc01d4249986a092460f43e3895a0b321e5c51d07c605dc38082250ac60f2a231c49d093e270a22ec00f002e17a210dc2250435081e294844b19d60a0c103405787f626c42598011001a118c22e8057094112de0ed89ac8967078423789b689572f342a244a1858612661cc820e892330f42f8418d8586124c0c6445983b630f42e3439192fe26e21b4c9af0f2a15821b0cc1f1869061e4d3879f030d0bd62d283608437053410d8348851725fc4dc424d934e1e542b1824c81c726b43ca856301c509fe4dc848904fd08562e189b883b326c415c8391042a0a2c238845905f60bd20acc15903b10a564d9821108820a5420b42d18a920b42182c9a9126e13941b4419d860a06721abc9b5013a11f41ab4485934e17f4223c8d306f90e7e24c89a685a317dc44782d085db269c1fb85630b0909c633689ab0366198c4d4426f879a111a04bc62f06d1021e527839e8107020c04b81af04e1020e0d7826e806300c404182ed010d12064d3856311aa1e542ca837c86c3134c1b081c0811f26044d74073857201ca043c08f010d11fe1b3800302c1111e212844688af08944b7827e888f0aec27742f385820bca221c3db0469107631789370215105e2808116882700640d989a885cb26e431182e486d326a4245838a867712b41b4430388ae0cec4d44225892226da0e9c2a9098a26b20cfc19f17ae05a40b58bb1175e281c5ec4191935626a435e81d280a301440c841a7844a069a0f4c1e906050d7e0f4835e881f0344207417d82fa26e2206c645134d0ea627a89ae83670aec0d9413b875204ea134c2691371100631389b887f726044d7427f937209fc1f443cb879626b2146c28d13710a961fb82a4845708ac4d342cb859612da1fcc3d308850dce41a837287eb20d4200416182c235120c2c1850b0d0fc600f801b03810f860128021038100b6188802d060d064e0c989a887a3077416a895907110d5e1ab89b4879f048c1b341638c56058a1b4c50d06d10ec64db83b114060e9a0b0cd4706ca058216fc9a70a12164c16f43c982ea26a21abc28b06ad0f0631e89ae86d70dac4db41a9940a06a21d5c937135201344d8439b8926146c08940c98192161a17bc9a90ef2195c17b436f8c8226ba1b5c2a104ad0da65e189ab13522ebc1b185ea80b7016c1f24065910601944404287936e122429d4239847225bc1f44285850e0a121afc303084d0d7628c81c0819310bc4d58bc5179a0322197cc050a4630842634303895a10bc5e68545180e0c0c1af81a685570f441e784928087010c4d4422586560f020e3cc130449071646a863083832f5c5ec81c713520d8c4d581c50381069e256842f179a151416682ab0baa2ff419581a70ba20fea194c9a7047212244d6856301a90c963068dc2863f10fc30242f382f6109420d42e981c612ca170c533063e08fa156c5a108090a96153830684b31f1c242424d91aa0352125c2530c3109260ed8c10848f0a0c22742438936096209fc315063604fa06ac4df01a908fe6138c29049a091c12183250651083e249837e83e3134c2d2811882a31dcc3178392827f063c11f40c38a9612aa032c2a70579006600c897f137100664c089a712fe0062025c1af0385006600c83cd136d00ee4d68569069100664d8806307320b2432081b3055a10ec331801900ca0d042d48343046a17a420d89291236030c01d813f009625f44bd843b059200643b787630eba145c0a888d304920ce20a8c43b136e0ce412b84890a9e242c2e782a703e20cbc26f82930bc9012e28b804a807701942d489b100c608d41a085e90876190416489291236106c1cc81b3055a198c00c8151135a158c3ca843b0c82018c16485a9068225f4494841b0bd208d41cc80190ec61d8428b820f11a61dcc12d843b136e11fc0ad85b70282169c124803a82a3145c02540c385ce050423f89b6809726dc23f815b02820fd42d380bf01fa173c11483a707560a9c324403b936e) (ReplayFast.packedGroup 6 0x59412d877317620d3425682490922015c68d833702760adc30a82cd04ee05cc1d98055032a0664214814e83270ae40ef8236829f06dc1f34057936e26cc698831d19be015c0488dcd1ab6053c66441759b7a36fc029850b02e3244426d413b885604ea0a9c46f0742078a021c153136e26c44c089b30596010c4d68171136e26044d889b30572010c4d682cb0732117c1d0813500f505c609a809682a726a43b9862f126e198c05f8050812f0e6411a8097042901ee1cc82350839010e021806b130226dc4d889a712d225fc09a89b713660ae42b187950dc21104165804d073208d43108387041e03440b2813307ee150c151825b0ee60fa414781530436089c16c83a700f617340c9405193521dcc31789370cc60bbc028858c82b70a7c4d340b387c21812028c0b3033a014208fc0bb016e0efa021c043134d026e4da8337074a04d404e83570926092a021c0431365025e1e983d50839024621b83cd0089010e4db89b513620adc22083a51302185430e82b9066e12641fb83af07660344099815b012210b449b83ab05e226a417d831902e204ec1f2804306f502464db815b066e110403580910136028c0598509012e05c40d681bb12fe0b92048c9b7066e11041e7815b023e01ac4d686e10f2a158c1b484570ee6151c1a489a904c61a840b8809105c90596370840e829f334422582830b6613ec2278d3d029d001e0038406812306ec0d6404582ea08ca019c0330b06269a019c03302ca0ef2019c0330b06269a019c5a313621584375877502ca18444db8dad1366337c18e82b91a620d4c2ed8d1b130208641e683d307aa37346ce89690a22011459d80c91ab633244d88df7135a057c244806b02e60d0c61e82e50066099c12f81a1178a2f342eb82071b7a0bac0488461083900ce4d880330c41011624c8343008908664d685610b4626dc4d889b30dd61ba4373877502ca1844244821907d20e841a185710eea05cc4d4866304b115c62888135008b01ac0898045019d144637486e70eea26a43318259926e18bc288857102a20b3c16e82588bb726dc2b086eb0eea05943088400883b176c107417f9352198c49b862f083a05fa2d1c9b70eea059430885610dd610044da45618eea05942b0459193522ebc26985a287fb0ff423643ff87fe3492241cbcd0bad0fce60984831359081e2c883f30be2081a308c1dd0ac10bbe4d4869d05dd17be4dc83cd094608520b2c76502c90f9e1bd81bb07cd14e668e85f288e317bc29c42bf892618720b2c16512fe26e210fc2bf08e105960b28795134d059635289ad035e01ac4d9821f02ca26da10fc611136a25a42a689ad035e1dd44d4862f043e076c29289b68c2325fc4db845d1359180e25e84fa89ff334427f459b817602dc16d44838bce120a245c5e707f90b3e4d4848b059d156e602855a82cb057c22081648abf157c0cd44ff8a6e166a0cec19d09fd0d464d586b906a114ee4d68c130552180a110c2211b4113ee2f984fb0a75108615484208907306c236c2a908f10dee2438483138506e604e846c81030dec6ad405d83720174040460d937217a4200432799a60c9a1dac9b7076a288c1d345fd8946083a14fc795053d0b4e4d3858305a5170e2e189ae8bf736f44888dbe8467109411945f793620c744d940d781ae26ca22fc13308bd17d61a683fb176117ae1b185a38c3e178a2aacbc30aa9166e29d8cdf19cd0c260a98a1906110d361a685450b46166c1f145e5857226ca0b2c1651355176e15c89b28bb30ff423c842708ff0aa42ba4221844211fc6a745d78a8a13dc09e45d58bc613dc1e245d1936e10d41d845898ab216222e3c9b512d20ee22e1c779053516de44686110c5905460a889a88b3f17c422c4591895a148a239c48903b611ca2c3c3e30bc515d660885e28abb26b460982a90ab7306c31f413d827a15142d1859b0c3d15560648bcd0b460fec5d8861e8a93023c66444e1885e179c5d8836309c22eba0c2c43103090fce1e184ad0872148c1f941b5819206d229dcd030bad14e668185d8889b340c22641b18aea06c229bc57519d914a629481b0837f30cc0df44279866109a0cfc19f181114ae0cf8c0a8017067c005416982d23022256c16918150f0e0b4800a86070c0c1e143c586060f12217c303180d0d36256834c882f12b4217413d827a0d32182c09b06090cee20b89b283d30cec4dc41a783d2069a159c15b056514764bf89b883af25fc4d7415983ae0562259c88b0faa0a4a04bc9a90ee6025a0c2c43903090fce2f88166830b0fcc0b340c9827a10ba047c9b3096626bc61e81c90a6e002c28e852b087230245fe897f134e26bc3ca89b90dc212b421781850b0e03245d783fb092a023c25280d1057208dc09a89b68a6f05a4217813d167514d64d68c1305520d82298c9ad18220d541b0452b982626b400582a9087914760058c0b087112ce2598c3d0391144e0d283808967144c28e84b3001610e460582cb07f6161c25645138a2612b228fc9af07831e541e0451d885e12b2259c169033e05ac2598bc28a37067c5fe800b181210e2289c42f02d2002c5d78185181610e461e81c8810f021c4d443c980320f220e3c32b038d143e1fb88b307320b041c0450d813a11f4232c1df0405071e31981c688bf117c232837e8a070b0411b45018596044a27ac47d0f8e)))) (q (q (ReplayFast.packedGroup 6 0xc9c1ff8d38841f26cc21983190621069e2d984d508e206640d3856d1a3a119c1a9820e834f172c1668259034d0c164d4893702c726a426b8163023102e605c811885d7370417542cd9a620b32181c981135d0bfe24581be834f15b423381a685f716cc2f984bb03a2119c0a8800901860b64246857703fe356c69c89810b9630fc20141e9859e17cc25d8577040217842e58d390ad607ec235815103d2002217ac48d05b107a606181e903f109de4c089ae842b2ff410a8050841f12ec0d3c1510aee002424682d90185067669c819d0aee123410f81510012030c16c81f909ba09dc26641a3834e071c66981a28377105c0dd820e85df1554064848283f3371c0fc42eb9b8e0bfa087cdc5021d0b666e281f8859f334c29b41519b9a05420ccc63903310b36226819885070a0c0cc42ad8c72113a01fc03f06950a162f3834a839b07344d94215850a085214fc3990839015e02b89b883b3004400b81d885231754199428d861226ca142c03509c109be0bd826e8443371411041b99b5a368c6d88dc7064a06e2140c3cd0825031e06389b4821326a44da893712d2042213dc7c70b8d04264da854d030213ac084422785720e3411341878a12061a01ac035041d09de1b2856a84eb13c42fb85190501098e4dc895d0519097e1f7822884b314140ce40e781ce18a2128cbfd175e30441e289ad1352131c2d6424b859213ba124c58306d1072e142811280a32ff45d7834d180a26a403081cb08f214645fe85d908f2074c02842338ab209d2113c3af0701078e0ee81db069106d615681b4835b0a9c0aa41379786089c4d540c7818e046204dc56b03c636840dc8db1026e06b404d855e84572ff41f885e30c1e131428c84dc837f18fc23f81be80af257402b422793522ebc1b18586844304dc0dc421997fa0fc428585e303a616fa10ac21504320ff42768060843f36b4235421988da08566088c1b135a11e418585d8841f105c2fa42078a56148a079c06108f103c607880f3076d06ee0dd834c83f3373418741f587320e0a015c02b01e907b647681f883730bfc0dc4137832e0f2c23a4131826204dc2dd41e99b3a13320dcc10f0371079620281b483c736b44db8dc51b8e36f46df84d11b62102c11041bb89ee12aa0dcc0c3001106de69c85f70b9500d609e84f7006906866d081a0836b353c0f641ad8822370a0d4c53d08d1068629e8db6833b34fc6aa41999a7a11520cacd3d1aa905fe218843c82eb0f0c21c400b801610e20b8c431087105466fb8418821f37dc14840c39bee09ea053c0a70185034e44485b68147028c18240b592fe26ba04bc1b9136902464c089ae80f70cd410f4061807e0c0a02ac603136500fe1a6842e806b06d42a2403380aa12944c08055006626cc1658035007e26c44db813500f500d601a89ad0782269a01ac9b1136626dc01982cb00aa13e44bf898100c226cc27c8981006a0ae402a89a700660b2c4db89ad0f2a024406881a5068e04d411a4091936613e44c082b900aa00cc16589b7026a08da030c13503b6025a025c28308a100fe4db83d3074100ce02a84a51302356c4db81a90122015424480330332346c0d0835312d226cc2208dad1352198c49b87730c5e02fc5d7816b1b9a25ec4bf897d1bee02d40ce83411a6200fc1eb88ed11de0ce41b589b1199215244d38b3b07ea07dc2a0813d059e046c2568523164e078c1f58d9d032a0bd42f6842f039615742948283009630f43b283f3073e13fc0ba8250809707d40258524807f06844bf897d12f626dc0d48055006625a44d984411352198c49b81510ee618bc4d3803f0ed21d941cf806102660ce4173817f021e05c2030c7650ed226c415c839913521dcc1c083f700c205fa01fc9b300aa26a43b9862f0cc626dc0d081a9033a26c415c8399068202d40af8489006625a40698381019e03440f181c3035e149401f822d0529034e4d4877307ee034c0bf419d80aa06a44d9819d07060e644d840b5834225a44d989a9126e1dcc3178663017e030c05a817e835326040d089ad136602d44d48773126e18bc33180bf12d226b4061817e816b26a43b986e1081e198c2c688ed11de26c41cc82b9134e0e042b1879503ee0fdc05a41a180aa26d4252819980aa26cc0cc89ad066e25fc4c0861d033b26dc0678133074207a20ccc055136626a43b986e1081e260430e40918122128c02a4091812226dc1e6805483270b2c0c940919362024420989b281a7269c2a585590e26034c11541958f9a244c47c409180aa02444da833708e626da019c033006902464c084a7135a26cc4d38195136a25a40cc89ad094e26044db89b3134e06544da8019135202444d84199937223ac146419580aa0e543ca82c9066e16641c380d1078200d40d240c38162030a0c9c9b708de0e840894173934e1654206416d880e049426e405380a617ec0b6817482cb36f46df84d108161812028c4d30b4a01420a9c0530bf6271202ec21100ba045a0a7cc1b085e02cc2f3413b985206a461340d7804a008c06b409b8036007406b4057882a0a3201ac03500ab25fc4dc40518b3a0702021c9b503be084c25b4035806a26a43b98663126e18bc05f8050806b010c4db89b3059600d40f28152806b26c44db809b130226dc4d982b9009a15244d683550596010c20b835312fe37dc0c980350266) (q (ReplayFast.packedGroup 6 0x9d613a8404849b269c2ca81e4801b003400980cd0a0508264dc89b50086125a0f2c9ad134e038c126414388fa0cdc112860909c626b207fc4d501f103ee4da8d1b06a6079202cc9b7086a0f34274814300b2114c10440f7930226ba056c9ab0f2618d407f80ad01f603dc1e3891911f109562118254852b03d42ff80ea852715e411c402f80360084011802e842726c415d8516837b25fc4d74097936a084c224407d80fa025a059c03317fa2cec17784a9029e109c0de80b284bb109c23c8149078908ae12e8bfd019205a4177832f02ea111422582470ada12a4246821f02a2002406182d903f2059426683130ad608ac2ee427d934e158c273856905d1034e2a880d3044109ee1a2882f070502964d680a5093909961cc823e84b30ae44d840e7848e367425d81d10aee039c4db423f8c02149a0e2c563038a13cc44140f98b9617da073c48d043e054400480c305b207e41f8816504b2133204aca23012a0f741a7829907bd037e07380f9125a247c15880e501be23e201dc9a7135a158c01d82df04c900ee4d389ad0ac60b7c01d420782420a520abc9ad0552304c5fe80c902d214d40ab41ff89e2049c20341f7870e0fdc06a41ed9362332418e808f089507661708321047d075e09e89ab17860d8c1c6418182d20cbc1b0835d0955055e09e855a829f2cec4d38bfd066611e4189814982760c7a087cbfd019205a42aa832f178626ac4d48baf06c6187c17f4109869a12a41d68bfd07c600cc5e140b5936a0e5404b4033806626ba048c48d012102a666f8054814f2f0c1d089aa8123043c266818080ff26bc28e89b7136226cc0a78a1f06860d0419b8d3100fe26b4048826f1a3626d41a989af134e147c5938b3b12fe337c0ab4091829e0cdc4da89af136200cc03f89a7135a1b844d5827d01221e641a28a1f13660ae41cc89a90ee60a6c207859307020fdc4d489a70ac60fd43cc866d0b1a25a40a484b5014e12cc08c407f829e0cdc698834106860d1450f89b1136626dc03f810904de346c4da8353199226bc4d88549187a00cc59d85551786269c28f82070be214a412389ab0f32160c054866d12fa25ec2a683a9016a02446ad8dad13660c7466f85b30be612ec2bb820103ae269c4da84d100a608a4272827b0b5d075e23381510012030c16c8d9d091904260a7833700fe0d14084407f935e25fc4d8814f143e26dc1a0834313662c9c03f826f134e2cec19b89b506a6346c6988cdf02af26bc4d8854913660c742258247006626ac0488d5b17860cd42aa8dad136e332461e8d9d0ada055c6ce89af006626ac1b181d70a7e07b20ebc9af006602446ad89b10a9226cc18e844b048e15b42aa8dad136e33245e18c3d040e17c42d985f3097615dc246846b02a2002406182d903f2059426683130615055e5d8861f06d217c42d985f3097615dc246846b02a2002406182d903f205941f884cd06be177a03fc9af006626ac59d89a7175e053c69883371a3626d41a989a90ee6287c33689370c5e02fc0ab89af006626ac33689a90c5e24dc0a78337136a25a43b989b7091226cc1e6892900fd055e4b48cc9135e26c42a48c3d006626ac5e183350aaa187c1b485f10a52091c4d9831d19be16cc2f984bb0122356c2bb820103ae0d8c6d689b71b3a123423581510012030c16c81650a160d7c053815680ff26c415c839911f6042c480828f0a2e01fa0c0c2eb077504264d78033135619b42c689a90ee60422081c9a90c5e25a40c080bf045204640818292830f07fc6988d38829f26bc0ec8187029d07664bf89b8829f26cc1d5837f135a26c415c8399134e0e9c1db8dad1b3a0d5461e89af006626ac6088bb11786147c59383e3167615540a784791992152419a85310be214a46ad831d0f26158c1b7897b12fa0e0c1c380d11a620fdc26f82330649061e4d8837f135a26cc1d582b90732269c1d389a9009a26bc01989ab084a128c1788383070e0be406880cd019e0fdc0c382c705e600040ec89b50a7e07da1d5c981135d07b64b489af0f261b8424a89370c5e07b42a043a7935e1b843b9840f074d0dfe4d7837f12fe26e21bfc9b7135e26c41d5839909120dbc4bf85e506fe04cc0bb404b809617242b6857708ce12340a882d90777030c004c36f00110ede4bf89ae825704ac27843ab930226ba1d3c36f06fd0c062f0830f0b8a172a076c9a70a0e02a4076839e836b269c2ca824c81db182c07641579b3a33246d689b7182626b466f84d50b9634e40ff848d08d6054400480c305b207e40b284cd060206d2084c5c10211029e3178773014d01fe2b380bf0242173c4db814b0ba2055c03f4233934e014c119850a874326a45d785ea852318141af425f982626b4148846c844326ac3cf855304bd06de0cb8220832b346c27f84d51a3606540db438d8c3e0cca1b4c285007e0f842608604829f053c26083ac84b3071c12c42918aaa2f0c4d589a9175e0d8c30f83ac81672cec5d7861f0b2202ca079c0f309a9053e59d813d029e269a059cb3b134e178c0598290867311e4261833280170ce40054357833e002a1a5c52b00150ce60dd852a866b0bbc2954333891611b42ba842684f709ec4da4327936a222c1dd432599be069a188cc110951061e0c389a685630ac44d5430f864e0ffa185c3f30bbd0c2626681f8859b073420242598ad6) (ReplayFast.packedGroup 6 0x1b8409e89ab1786043c6988bfd095a06141b1861f0ac60d4c0eb802d19be116402a87190e4e1cac12384bb18520d446088d9d0ada15dc2f1848d0b7e11ac18080d30562059428581b905a2066c59382cc805b26dc1558271086a033c16080750516016c05c8019068a08d4370802d13561ae435a817d04520a7403282a7054a0c6c18c831500b201ac036811700de04840f384d712460acc16b83b4805b0a2c03a805700b61b8400c89ab019e08d41a289b7055609c43ca82c1005a0a9c4408221123201c428381b3045101c611089ab0f2a13641cf82290c0e02f416d877b0aa100b612189b7086a0fdc15e8307005a083c02c833f062e0844035806d029a1ca41cf806f00e208c409481d504e6121c1bd8191010604fc13c410580ae26a2081c1df046903c61a284ca817301d402b89a9003204441458563068a01d402b89a9003226ac058879301a902c61458c3d00ae2ebc0b589a900ea00641fd84ad00b61b845fe832f0be2061437783531a620d144d583631786047468d831d07320b04068850f116e1d7c6ad838f00e6269c59d85830a82075c59384b30362091c05889a9003226ac32b87930aa624642c040b18b2e16b416785f3097615dc0fe80f080b70a2c4db83cd00ae26a403a801913560d8c5d7816b07f612b45e18399017222dc59d861f050a0d2c61e85f103d6269c2c18b2701a2356c28783531a620d1408e8d1b063a04ac1128111016226dc21a801913560d8c0b583fb095a2f0c59d861f050a17c44d385631a3617cc081888b110a337c153805500b60a42081c9ab06c605ac1fd84ad17862cec30f82850be2269c2cb835f19be12f2058c4bb0aee02c40fe8459050502c614582c112361d8c1cc89a70ac60344287834500ae26a403a80191356195c3c981b3020a015c4d48075003226ac3c98657051626dc1e681b3058210d448d8763073222dc4d385830ac60344039838f1ab6143c61e834506c6047468d8baf044a04c4058888b110a0a9c02d8605020603c2098c9a7135200644d583631a362ebc2cb80f100fd04160e284cf020a08a426b84b505b504ae4d38563135200644d5865705820714267810509ae248c11041119356195c3c989230aa503c65938b3b17860d7c6d689b70b5a090c6ce848d08d6034c6de8dbf080e1024205824f01e2049409540d381220ac466f8300817301d414583531a6230f41a08057175e05ac4d4801907f612b44d586570f260d8c5e1811d1a360c742e1849503862c9c5fe81110ede0f8c1978185066617c40d8824702620dc40408493134e2cec2b18cdf00aa12ec2bb81fd036636b405c89711b3a1234235821b0b2e16b418082b10122054c0298446817336b402b89a900ea00644d587930cae0a2c6988353187a2ebc0b583fb095a2ff419785f1023a346c5e183e306c60ccc66f8055097615dc0c281b1048e07f40d989a716760d1405c888b053a0a9c08380591b7e181423385ad0602082205cc28b134e158c02b89a900ea00644d587930cae06cc1a280d511ae034c4db8435134e0d14160829d00ca0a9c18d80590676248c09080b882630a2c698807506a6047468d8c3d00ae2ebc0b589a900320fec2568bfd065e17c40c28bc3164e0f8c4d58363066606c41238243068a195c3c98399058205ec6ce89811ab601cc2b689a702b6158c66f8055097615dc11d8cdf1676269c4b8896d046626dc6d6846702fa024409882b10b5a0c0211dc0d51246154a10dcd9d015602c428580910562172c26a8cc88413367415880908367248c2a9417b87ee22c41c0411d935e0cdc1454075936a0cdc1c889ae80af26bc02b807507220d0c13789b680af06cc4d580f7134e158c02b8337069e26ba02bc9b5041205ec08e80cd001a09944d782df00ad05ee160842502f613bc4db420986820d3c4d741e5978a26ac019851a81870b84061413985c226e409c83cd136d04e64dc89b3043626a425189af134e0b041cc827104120fa41c48139003208942b781e50706034413e823b136d09f64d589a70ac60b7c3ca80a5042e07dc13e84f501590246170809081cf0b84073422b85c208aa0dec1bd13710e364b789b880970b84025437f92fe26e20dbc2e1036d07a617081e883730b840dc415185c205420d3c2e1034d0bee17082fa833b0b840ce409b85c2026a1b4c2e10bdd0d76170860c86ab0b8422e434f92fe26e213fc2e104fd0b9617082e482fb0b840be426985c209a2192c2e108010c861708496863f0b842a7430b85c2174a17cc2e10af50bce170823a82ef0b840bb429385c20faa11ec8eb137107964dc89af135200644d589a7094615bc2b182df07d2089409c8795116e20bc4db823d0652079405687c70ad105ce4d78225134e15bc2b182f302e601ac2c582a705250bce4d3856f0ac61e541c183870b16034415381a500d609ac4db429384d626da10dc9b9094626bc4d989a70f2a0b041cc8981001a0e0c1c382c701a20fdc10483e902720a4c2b181a50b1601ac153830b094626bc4c082c107320e1c1fb89a70ac6162c15381b313560b7c247838301a2056c006831b05f20bcc00085690436246c49489030b9e0ed2185c26b136d05661ed815885ff2f141c642eb8b960ac2170c97f135d0aee3ca89a6832705640c942b19a620d4c257405f80be18ea14cc9a70b1e26b203ec07d06b1))) (q (q (ReplayFast.packedGroup 6 0x1fc5fe8b3b019205a412980990a320134664856506ca04844d68c110f2a158c1b08095072e119461e85f1012e0d0415b8d1b0166034420780b5164e03a401a8129024e12a4240837d08f2356c2b7804b093e05b2017c02f008e081402f8203135a03d40c78241012a0024249839705ca0a8c24f8375041e148205ac5630b6a1614320856e81670ae41cc804d0c320a5413b82ed0709025e0f0856304a60134249839b052a16142528264812b009c11e8262811b0d4c30d40699a6201a2025c4d50b960154025408b80b20ac2042c1a50a2601f6004834680df118c03740799a360baa037c37b02ed002e0198bc3001501a6156819906a614e2021c9ad18261082013c027051626ba013c027135a26bc4da8355136d009e4d78981187a26d419b839512f625f41b7806f1352010c1b18baf02d61e4c04281dd00fa170c14d8495164e2ff41a680b503b6077c0b4832f030a30442f88109004e124c4d38b3b04ba367403481b11366337c1c383f702b608cc6d68078804f027419b83950962191c03480270bd102161b789b5064a26da03ec9af130226d41b780d10c3a26ca021c9b5135e010c1b789810c3a26ca021c9b3136e30f44d780d1136a26ac0198bfd03ca2f1403789a9175e05ac68e807d03ba076c0ef89ad182202146ad8395066e013c0678493081e04cc16289a716760dbc0c080430ef20e1c0bb85f103d6331c5938d3107ee089429480b31b5a056c07184ff06ce039a03ec9b5066e01f2042c981135d01f64da847d06de0b9203cc9b51ab60afc0088cc71a6217dc0d3406f837a01fc4da850d13620044037836f00fe26d428689b1002211f4129809d074a01344d78981057e0cdc249826906420d6419880f5010a0252037c36f136207844d789810319013e4da809d08fa0cdc1ca807c809326dc244815d00f100e64d48253028a14ba015c9ad03b626dc179802b007226cc61e89af02be12240a5808d04fe346c6d68193010226b40198d9d1a620d4c5fe8b3b019205a429a8c13055205fc2f881eb08b2091c2b689a719be0c744d48baf0cc624dc09e84a908f201540f484bb0b7e15dc246806d1b7e0fc40b28913081614ec1e2861f164e2f1412c82f702c60dc4103402b936e00cc4d681db136630f44d78cdf011a1224149847b1b3a09fc68d815f061a36b41548c1306a634c45fe802b04a607bc5d7852502d6099c59d8169027a055c02b84a9048e11e402a84bb03a226046ad82270aee101c037402b9a620d4c4d6803303b626dc13f8d1b17fa2cec06481690a6a304c154817f05e626cc61e85f103d626bc22c8247134e013c144832d09120a4c1b5834319be095c1538441011a36746d68399032609945d785890b16221409e888b095217b423c805509760744045888b135224dc33189a7051226b40af81db0b061de404b81f3056a08340018049060a00aa04bc525035e0df42d585b104d9022e59380ef078a13742df806d00b2025a027c9b7135a076c244829313660dac0af814b08f6013c10e822d045e07cc15a8267042201241cc82b901ea04b404582f0812f061c246408d935e104c4d94087873a021a00bc0cd0119004e009833708fa128c0ef82f88023004400b809680cb054403240d386de0bea061c1bb029d02f61cc89b0814b09ec2b94015802600541a1829e8143028405240bb849226ba05bc2390719021e24d825480c300cc12f4059860226ca02bc32f030a167a004c00906820dfc4d7400980120cdc02b40098012015a01fc6130561002624989b1010203441bc8059136e36b401c80cf08de26cc18e89af005a2cec06489b506a634c461e8d1b06ee0dc4664807f17fa05a46ce80090102114c2448c1119be2cec064807f17fa05a466489a7136a0d4c6988d1b03da091c2b680d3175e04d41018bc30aaa036c1978b270be208aa004c29319be07b4123856d01e601ac004826104b6094c0f780dd01b20c6c4d48baf184e2c9c5a88663007e018408f85f1032e0bea004ccdf167603245fe8169063a269c4da83531a62346c0358261063600245d7813513561554283832f032e17c405e4009967603245fe8169136a0d4c6988d1b027a034c1978c110be216cc2f984bb0aee123423581510012030c16c819709e202ec05b84fd028205144d48937010d03ce59d80c902d236b44db89af134e1e544da83531a6230f468d839f081a235c07980c902d230f44d78baf026a155419785f10b6617cc25d8577091a11ac0a8800901860b644bd805281e704f4069832f182217c415482870b6617cc25d8577091a11ac0a8800901860b640fc8dbf02ca13442668913056203042e58b2701e5034e59d80c902d226d41a98d311a3604f4069832f0a32074c2f884dd0179034e59d80c902d204f419785f1095226d41a98d311a3611e427f84bb0aee12342358cdf02a2135400485cb01860ac418440bd8b66119c2f98151097600242bb82f50185020e6d68d311a3626d41a98b3b019204f4256817503920cbc2f88529048e015425d857703fa12342358bc3038e0cac18080d3056234e40dc809b00eb066c001827480e32f0c4d58313042901be246806d88ce054416c80658186002202cc0570682077c2494057851626ba016c105136e0aac1388b3b0192269c61e80811b5a00b40678103051500b602b8075023a016c5d780191a36) (ReplayFast.packedGroup 6 0x1c7c61489a917fa2f0c5d7800d1a3600f40b583fb00460d4c6988bc306ae30f40cf8c1106c217c40f58459048e337c02a84bb1ab615dc1008dad026e16fc02c82b103f611ac0dc819b080a168201ec981135d00d66d6848d1a6234e41a982b10136024403a81b8804b26dc4d38025135e26b44d984a3006a07744d8803780120e6411f80b8806b26bc1a4814d01c626b4012800901e202842b189b3059210d425183cd006200d41cc89b0806b071429382290b16139c296845b017226c2012c9af014226b42b189b30592128c01887930ade00944d789ad09460f3437883d1006226b42b189b30592128c2b7858b135e028433680290f260b7c01d8217020202b406a81b501a202f41c1402585be085c126829901a207d44d8400d806226cc16489af135a1e4c2518337134e158c2b782df001a141c01280a1042e0ba40ee8325136d00c64da8025136626d44d389af0142128c4d682c90ac60cdc2b7800d0a0e0b7c1ca847d013a0d644db83cd064a07740ef80e3055e220c43f833d054e17f403d89b0805326cc16489ad094626bc0148031079a26da018c9b3135e128c20989b0805326d419b89a70ac615bc00686a1004a078c19289b6804b128c2bc8142801b26bc3c982e3001a1662011cbfd182212a45d789ad187a0ce41f1401f891a2ff460884a906a634c44d6833909aa172c1588d390122086404d400d81a227bc0424005936226dc00284a301ee00341cc89b30706033c1638177009e00940118211059212240b989ac800b26cc4d380250046084416480311356128c4d78005046a110c08189b7086a0a840248155057a26b4058840c800b0d044d980f709460034002826f136d0016018804f135626bc4d389a90cae001431586b5136e26cc4d589af0f32062c012802304220b2425183cd054209ac0aa802901c20fb4125891f01ca169a002c0f7094626cc698801f004a058461e8031167615545e1833500fe2ff419785f1066e346c66f8baf1352075c02a84bb00ae091c6ad8577040226ac4d783630592269c1cc80cf0a4e013c3cc8023042213c40028605136e36b421a82a108ce05541698b271b3a071c0458090806736b423382088063013c4d789b3003226a4165803103b605641b489b6806326cc02789af003226a416582c901ee128c01a8033009e26bc4d9801917622cec09e8bfd182212a44d389ad0f2a158c61e80c902d20cbc2f880570046007c2788d9d01ee128c69882c919be356c012816101ae0fdc018806b06da02bc0688b270b32097468d824700aa15b425d8577035226dc6d682810122331c01f4031987a00cc5fe8b3b019205a402789af136600645d8813d00ae008c00f84f1059210ec07b8cdf004a058406b8077135e00645d88b3b027a00cc5fe8c11095230f40648169065e17c401883cd136d00c61d783b3135e00644d480871b3a128c69883c908760b246ad8c3d0826106c663841f0b6614cc03484790ada135423884bb0aee06a40184035868e08d409a89b68063356c4db8dad026a0fe404882bf00f100be59d89a70b7e0524128402197fa0ccc07f401b87b210ec00d8019135d006e02289a8802b0b0c23781ca800f0a2c4db89b106de2cec03f8007187a0052003c007175e05ac09e84ad17fa0cbc61e85f0802b36b400a8981066e0c940f081df09420adc4d94015802a006c4c08d5a8037346c00d8cc8802b001c5d7813d0a3211e4010851908f2001c5d7813d00fe2ff418880270aca001c03f8051164e0dcc4d48779175e2ff404c813d0cc6048424481db045e005400389a90ef224dc3318121004e23bc377862507460b9c2b3872d0e5e041c086810b110203c42be401586060054017862b0a2a05bc06e82d50062001c4d483990ef224dc3318121004e20c425c89b30232096415d89a70b3615fa018c11502360bf4237832d097207c426b82fe805f001c4d48779126e198c01380a3071602fc1c982dd042e04542e085b901fa0c9c063402198260184264401b9b3a34c41b28007175e05ac09e84ad02ea059c0d882470ada048427f819d0bee172c66f84d4800f001c4d340178ef202ea003c28b00fe2ff44d88b3b019205a428c801718220d844d685630f2a26dc6d6802f04a60264664808f07320134698836500360e5c23e8c3d1b3a346c2f885291366337c123831d057216cc2f984bb03a2008407a855701a200244bd8277090a356c2bb848d00da36f46df84d1032e244c06085f909be01ac17688d70ade09840a9849f062e001a010c2b9003604a409284811ab615dc246806d03fe127c1d9807d00e5005e4db8dad005e01fc5fe89b1167603240b48253013214641cc804d199234c41b28121045e0a2c0ed847708fa122461e8d9d0b7a346c0a285e50042160c00b828b136e0d0424483d306de05da00bc49301ea0a5401e80170062124c1fb88d504ca287c1224031806200dc0208189030626ac5e1855517622f5c3cc80ed0c3e0cbc02b850b1366337c24581bf048e0c740694017846a005c089403180d606ac2068222804326c403f81db0b7a05142f289b709120e5c1298099009a008404980eb01d20e6c0998125024e0d040bb806f093e073c214806705e200c404483b0805f26c41cc807f04a602640268023003626cc15c802f006a076c1bf403583ba26cc66f81ed13620ae418e83991b3a)) (q (ReplayFast.packedGroup 6 0x9c1a983b3073202140358d311822367468d8b3b019201fc5fe81691ab6001c61e801b136e01fc12989b1072e26bc00189811366269c3ca82b90ac60014068800906de0d1c1fb837d004e0d4c1d98399010a01ac6988c111b3a346c59d80c917fa05a418e8d5b000e30f40998441026a003405b8493002e00041518123087e051c14681f706c2337c09f88350be23324105803b01b62f146d68b270455006e5d7813d065e12a42f889b70266110417280b708f6162c153828d19be015c18a821103b2091c0e0812308f215b40fb8055106a20c4046803b0aee2f140d4861f00ca178c16c85bf01160682008c9ab0aaa26dc284832f0952337c02b8133002236b42f88247016e028410b832902763324069400d819a033c00689b0802f0134097805c800b0dbc4d989b1057226bc00189811a362cec064807f17fa05a44d3831d0732009c61e83830a4e02946648cdf00320cbc2f885b30be602340028003004e0d4c69889b313620c74047844b048e30f403f8bfd135e260459d80c902d2006419785f10b6617cc0468d5b0aee08044d3800700360ac42e584d5008626dc6d68d9d091a01b426e8165099e1c8c1688b2700e2005c0284005982212a46d68003004e0d4c69889b313620c74664808f0896091c4d789811ab615dc1008007187a001415885cb09aa11e40e984dd00da36742464019803226da00dcdad0009005e1a083431366005a00cc341068626cc59d8555027a2ebc00bc1350a01004e02a808c801f26cc4d7898106ba003c15f4005935e000c4c08d5b0aee08040fd8d9d099a0012005c17100162ff2008c133001205da006c1350029001623581f900c9000e4d9800d094626dc1e68489000603c40bb4003936e003424483cd094626bc0ed8177134e000c00b89b0800726dc1e684a3001a122403f86091a3626d41a98d31187a2ff400181770b522f0c0cf817913522ebc0b583fb065e17c40c289ab06c626bc009801105ee2c9c1f183330362091c6ce80050156269c2f68b3b015212ec0e885f7055236b460981a319be03e40e68d39030e03ec246846b0372027c664401380fe26dc1e684a3001a12240bb81db135e269c00980171361004e4db83cd09460034244800302ee16a45e18179175e0f8c2688012802301fc001800d136e122425183cd02ee16a45e18179175e0f8c00880810012006c66440119362128c164800d136e122403f831f05aa0f3430489b504520d6c00181db02ee16a44d58011134e149c4d78799178605e45d783e3077210d400b80190025006e6d6800d094626dc2448d9d079a182468d89b506a634c461e8bfd000605dc2d48bc3033e05e44d48baf02d60fec19785f1030a26ac1b183330362091c2b684ff097615dc246846b1676304c29d80a7061e337c01a4019934e142c0cb80c501960c6c0d64017806e1cac02d4013936e0f34251800d0912182468d89b506a634c461e8bfd000605dc2d48bc3033e05e44d48baf02d60fec19785f1030a26ac1b183330362091c6ce8cc909fe12ec0e88dad08ce14ec18785a11a72061c01e40118946001400689b7079a122403f8609136a0d6c164828f0f9a084c4d88cc90232065c090811709d20a9c00889b7079a128c00684890c12346c4da83531a622ff400181770b522f0c0cf8c3d02f226a45d7816b07f6061419785f10a52091c4d583631b3a26bc0688081005a2cec2b680430c3e337c0108195030e00ca008c9a70a4e1622001c00d094600444da89b7079a122400181770686004c0c989b2802726bc4d480191365000e4d589af134e2f0c03f8bfd033e26dc1e684a3001a12240bb83410686367418f82d5002226d40ed832d1b5a0d4c68d8d31000a30f44d88cc9073226cc18e826f011e092c4d48baf06460d8c0b584ab065e17c429482471676075c66f84ff09aa12ec2e581d11a72061c246821f0026000c00e8213097e0a3c06f8229052e2c9c0e3809b1302356a009c9b7001a00444da83531a3634c44d88cc9011e30f403f8bfd1786067c1e684a3091205dc1a089b3068609bc5d7816b135626a41b184ab065e17c429482471b3a2cec0eb84ff0976074418e8cdf09aa172c0c38dad091a087c69c89a7135e004c4c089ae8027356c01981b702ca0bdc593808280230cdc00684a300220f6423e830a802300440078012802326cc25182bf130226ba006c9b1001a26ac4d68011001a26ac00b89b2802326d400883371366018c2f48138802f0b0425189af0032006c4d48039092626041658236801b30444d684a3187a26bc69889b300522f0c0188353001a346c0128225136e36b41e6866d00fe2ff40bb8357033e337c01180170e3230a46ce83610be207ac22c8247005e26a45d7836302d612ac254847900aa12ec0e889b1063a332426a85cb030e12342358981063a2f0c61e89af1ab6269c59d83510c3e007a01ec0fb012100be2518341068609bc4d84017804a26dc1e684a3044a05dc1a083431366005c13789b0802f00c41a9800d1a3634c461e8029178601fc5fe819f135a2ebc0b589a906c612ac02b8247000a30440c085f119be26bc1f1833300aa12ec01e8d5b0aee08042f184a31b5a269c00b8b27005e016415881fb08d606e40cd84050b41008e01289b7079a128c112817706820d0c4d9802304de26c2011c9ad004a128c03f80290062) (ReplayFast.packedGroup 4 0x4d7828b000226c44d989b7056e0dbc0074001936e000c01389b10002001c1b789ab000a04cc01540078006009c4d789b313620ae41a98d3112fa25ec1b789811676032403f8bfd02d2002c61e80010a6a17c40f589ad03b6367400280d11a36269c6ad80070f3226dc6d6813305e6337c22c83710032091c021856d00aa02342bb848d00da13c4029831b073e01ac1304001800a000400489b703b604cc1b782f2800326dc00289b3001226c44d382b9000212942b74001935e000c4d989b1000e0014067807f001a077c00480cd002a07046088bfd1676077450585e9000200445e282ef095230f415c840f134e02d459380c3001a07744d780031302009c6d689a70f2a158c00280d106fa36746ad8d311a360d4c61e807f17fa2cec06481691416033c2f4800100222f14177832f0be206140d882470ada25ec4be805300da123466f80130aed004600489af000626044d989b1134e1e5406882b9004e26dc3208133068e138c1fb803b106a0a62006cc11000a00244d78003130226cc4d889a70f2a36740688d1b1676032403f8bfd02d20c7415c8399004e30f41b7897b12fa02141a38d3107ee0d4c2b1837d00a600444d7800312fa25ec4c089b31362269c3ca82b90ac60014068800906de0d1c1fb837d00a6)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x800086000805000000000000000000000000010084000000420000060000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x800086000805000000000000000000000000010084000000420000060000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x800086000805000000000000000000000000010084000000420000060000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [29, 30, 53, 58, 86, 91, 100, 204, 206, 215, 229, 230, 235, 251] 0x800086000805000000000000000000000000010084000000420000060000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ false
    have hv : Q7.OrbitH7.ext p d 14 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j3.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
    exact (j4.mp hpred)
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
    exact (j13.mp hpred)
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 125 ≠ false
    have hv : Q7.OrbitH7.ext p d 125 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
