import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1c631461883)) (.fork (leaf 0xfa1742d855) (leaf 0xc758730c))) (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1722644b889) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x15222414809)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1d61bc35863) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ea3945a875)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1ba3344e85d)) (.fork (leaf 0x15a2744688b) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1ea2f45a835) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x19e334658c3)) (.fork (leaf 0x1c61cc33863) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x1ba2744d88d) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1b235c4c859)) (.fork (leaf 0x1f61ec3985b) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xea1cc1a833)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1a233c64851)) (.fork (leaf 0xfe1bc3384f) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x2023fc70881)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ea394628a5)) (.fork (leaf 0x16228448889) (leaf 0x1398c2))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x11b806)) (leaf 0x1822f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 90 [94, 122, 26] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x19e324638c3)) (.fork (leaf 0xfe17c2d81f) (leaf 0xcf597242))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1da3946686d)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xee1cc33837) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xba16c0e81b)) (.fork (leaf 0x17e2bc4782f) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1de33c6384f)) (.fork (leaf 0xfa1b42682d) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1c22844f891) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1e63ac728e3)) (.fork (leaf 0x15e27c4788b) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xb215422815) (leaf 0x1da3ac728e3)) (leaf 0x17e2f45d8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1da374668cb)) (.fork (leaf 0x1d21c434867) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1ba2744681d) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1c23746d89d)) (.fork (leaf 0x18622c41803) (leaf 0x10de14426))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x2023e440879)) (.fork (leaf 0x1762d459893) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1b635c698c3)) (.fork (leaf 0x1e61d439863) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x5d03a)) (.fork (leaf 0x15229c52889) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1f63bc768eb)) (.fork (leaf 0x1aa2744a893) (leaf 0x128649276))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xc05792f0)) (leaf 0x17a2b44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(prev h 4 5 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ca334628c3)) (.fork (leaf 0xba1542681d) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x13e2744d893) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xfa1d42a835) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xd214424809) (leaf 0xde13c1780f)) (.fork (leaf 0x1de2fc588af) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1de3446788f)) (.fork (leaf 0x1d61ec3582b) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x2023e47a8b9)) (.fork (leaf 0x14227c4e891) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1be35c6785f)) (.fork (leaf 0x15a2744680d) (leaf 0x115623444))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0x1ea3946a8c5)) (leaf 0x3d05e0b816a2c852094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1b63346588b)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x12581a))) (.fork (.fork (leaf 0xea0f41a825) (leaf 0x1e638c59873)) (.fork (leaf 0x17a2844e81d) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1be36c4d85b)) (.fork (leaf 0x2022043f841) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1e22c4568a9) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1021c437831) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xa611421803) (leaf 0x85)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1e23a4728c9)) (.fork (leaf 0x16625c49883) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xbc5712e0)) (leaf 0x1fa2f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 58] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(prev h 3 4 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1d232463889)) (.fork (leaf 0x1021842f821) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1de3ac6786f)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1b235c6a899)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x105603262))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x7e0dc17827)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xe21bc3382f) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1822844e821) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1da3a4728e3)) (.fork (leaf 0x11518f) (leaf 0x138840))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xb355f2bc)) (leaf 0x1f62ec5989b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1da3446684d)) (.fork (leaf 0x104169) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1ea3cc72875)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1c23746a8cd)) (.fork (leaf 0x19226444809) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1de33c5788f)) (.fork (leaf 0x16a2cc52895) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1aa34c62895)) (.fork (leaf 0x1e61cc31833) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x105145) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1d22c454889) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1aa2d44a815) (leaf 0x12c651278))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xc3d802fe)) (leaf 0x37c3f8600bf16c2b84f03e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 119 [117, 103, 55] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 0 7 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 5 5 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1ba1742d84d) (leaf 0x120890))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1b22644a889) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xfa1d439835) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xa212422809) (leaf 0x13a2340e80d)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1a233c6584f)) (.fork (leaf 0xf61ac3182b) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x112a23)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1be36c6b89f)) (.fork (leaf 0x15a2744888d) (leaf 0x114621440))) (.fork (.fork (leaf 0xe615429813) (leaf 0x17a2ec5a8b3)) (leaf 0x3d05c0b51642904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x19e3346584b)) (.fork (leaf 0xee1a433863) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1422744a81d) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1f23646a899)) (.fork (leaf 0x1021f43a86d) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xba15426845)) (.fork (leaf 0x1e22c457891) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1e234466891)) (.fork (leaf 0xfe1bc2782f) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x2023c470881)) (.fork (leaf 0x16a2b4528a3) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x12e25449883) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xb956b236)) (leaf 0x17a2ec5a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(conC h 8 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 2 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1ae33c63847)) (.fork (leaf 0x10615f) (leaf 0xd159b244))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1e23bc678af)) (.fork (leaf 0x17627c4d88b) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x106a0b) (leaf 0x103e00260))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1422741081d)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x10616d) (leaf 0x129822))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1c22844e899) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1e6394718a3)) (.fork (leaf 0x19e27c4780f) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xb155b2b4)) (leaf 0x1f62f45d89b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1a23346284d)) (.fork (leaf 0x1d21a433849) (leaf 0x12689c))) (.fork (.fork (leaf 0x7e0e41b833) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x13224444809) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1e62d459893) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1e635c698c3)) (.fork (leaf 0x1e61dc39853) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x2102202402803004)) (.fork (leaf 0x1622a452889) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1aa2d44c895) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x11e88c)) (leaf 0x1fe2fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(bitC h 46 0 2 (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(prev h 0 3 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 31] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x106a0b) (leaf 0x1ca354648c5)) (.fork (leaf 0xc217c2d84f) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1e23b4728ad)) (.fork (leaf 0x13e2744d81b) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1ae34c63897)) (.fork (leaf 0xf21dc39837) (leaf 0x1308b0))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xea1541a815)) (.fork (leaf 0x1de2fc578a7) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1de33c6588f)) (.fork (leaf 0xe21b43582d) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1822844f899) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x2023846e8d1)) (.fork (leaf 0x19e2444788b) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x1de3ac678cb)) (leaf 0x1722d454839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1d636c678cb)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1ba2f44e895) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1f636c4d85b)) (.fork (leaf 0x20220438861) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xf61cc2d853)) (.fork (leaf 0x1e22c456891) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1021c434831) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x4f01e)) (.fork (leaf 0x1ca2d452825) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1f23a4728a9)) (.fork (leaf 0x13a2644a893) (leaf 0x126645274))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0x11d80a)) (leaf 0x17a2d45683d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 2 (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1b234464889)) (.fork (leaf 0xd619c31823) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x7a0d419815) (leaf 0x2023c4778d1)) (.fork (leaf 0x13a26c4a88d) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1f23646b8c9)) (.fork (leaf 0xfe1ec3986b) (leaf 0x106e06262))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xde1ac1782b)) (.fork (leaf 0x1622bc56891) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1c2344678cd)) (.fork (leaf 0x1de1bc35867) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1c629451883) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ea394718c5)) (.fork (leaf 0x1a224447889) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xb5563234)) (leaf 0x3e85f0bc1762c84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1da3344684d)) (.fork (leaf 0x1d61b435863) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x13e26c4b88f) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ba3546689d)) (.fork (leaf 0x13623c45883) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1be35c4f897)) (.fork (leaf 0x1722d452835) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1b235462895)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x14620c11803)) (.fork (leaf 0x1da2c45688d) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13d84a))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x11f88e)) (leaf 0x2023045c8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 10] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 1 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 90 [92, 82, 26] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1c631c61883)) (.fork (leaf 0xfa1742d84d) (leaf 0xc8589310))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1422644a889) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xf21d439835) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xb212423809) (leaf 0x7a0b40e80d)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1d61bc3584b) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1c237c6789f)) (.fork (leaf 0x19a2b44688b) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1da394568a5)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1d633c668cb)) (.fork (leaf 0xe61ac31823) (leaf 0x124898))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1f63dc79873)) (.fork (leaf 0x1422744a88d) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1c23646a899)) (.fork (leaf 0x102a03) (leaf 0x10960b414))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x1722d41c835)) (.fork (leaf 0x1822c457891) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1a233464851)) (.fork (leaf 0xde19c2782f) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x10ca17) (leaf 0x2023e470881)) (.fork (leaf 0x16a2a4528a3) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1a22c448889) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xb8569236)) (leaf 0x1822f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 2 3 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ae33c638c3)) (.fork (leaf 0xfe17c2781f) (leaf 0x122894))) (.fork (.fork (leaf 0x2602c0380400620b014010) (leaf 0x1e23bc758cf)) (.fork (leaf 0x17627c4d893) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xfe1dc33837) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1de2bc4782f) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1de37c6784f)) (.fork (leaf 0x10216d) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1f63cc758db)) (.fork (leaf 0x1822844f821) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1d6394718a3)) (.fork (leaf 0x19e2bc4788b) (leaf 0x1378be))) (.fork (.fork (leaf 0xea1742a845) (leaf 0x1f63cc758e3)) (leaf 0x1f62fc5e8bb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ba344668c5)) (.fork (leaf 0xf21a433829) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1f23d4798b5)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x18624c41803) (leaf 0x10e615428))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x2023fc4087f)) (.fork (leaf 0x1762d459833) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1b635c69893)) (.fork (leaf 0x1e61d439833) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x73066)) (.fork (leaf 0x1722a453889) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1da3ac6586b)) (.fork (leaf 0x16a2744c895) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xc157b2f4)) (leaf 0x1822fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(low h 24 [22, 20, 32, 8, 56, 88] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(bitC h 53 0 0 (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(prev h 4 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1aa334648c5)) (.fork (leaf 0x1ba1742a81d) (leaf 0x121812))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1da3ac668ad)) (.fork (leaf 0x17627c4e89b) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ee3646b897)) (.fork (leaf 0x108175) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xba1540e815)) (.fork (leaf 0x1622bc4782f) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1a233c4784f)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1288a0))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1c22844f89d) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1be35c4f85f)) (.fork (leaf 0x19a2b44680d) (leaf 0x1368bc))) (.fork (.fork (leaf 0xba1642a853) (leaf 0x1a233c668cb)) (leaf 0x1822e45a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1b633c658c3)) (.fork (leaf 0x398370680ce18823026) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x17a2744a88d) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1f636c6585b)) (.fork (leaf 0x2022043c861) (leaf 0x10c611266))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xba16c2a853)) (.fork (leaf 0x1822c456891) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ae35469853)) (.fork (leaf 0x1021c436831) (leaf 0x12c828))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x87)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1e23a472869)) (.fork (leaf 0x1a62cc49883) (leaf 0x125643484))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0xbd5732e4)) (leaf 0x1fa2f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(prev h 3 6 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1b232462889)) (.fork (leaf 0xe61ac33863) (leaf 0x123896))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1de33c5786f)) (.fork (leaf 0x1422744d895) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1c23646b899)) (.fork (leaf 0xfa1ec3985b) (leaf 0x105e04406))) (.fork (.fork (leaf 0xba14426845) (leaf 0xee19c1b827)) (.fork (leaf 0x1622bc568a9) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xde1ac3384f) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x14e29451883) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1d2394718c5)) (.fork (leaf 0x14224447889) (leaf 0x11de34270))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xb4561234)) (leaf 0x3e85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x19a3144684d)) (.fork (leaf 0x1d61bc3686b) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1f23d4728d5)) (.fork (leaf 0x17e2844f88f) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1c23746689d)) (.fork (leaf 0x11e23445883) (leaf 0x11161b268))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1ba3544e895)) (.fork (leaf 0x16a2cc4a835) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xce12423843) (leaf 0x11620c05803)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1ae2644b893) (leaf 0x12d653278))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xc4d82302)) (leaf 0x2023045f8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 1 2 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 90 [89, 74, 26] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 5 7 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ca324628c3)) (.fork (leaf 0x1ba1742d81d) (leaf 0xca58d240))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1b22844c889) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1ea1d439835) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xd212422809) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x17e2c4578a7) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1a233c6384f)) (.fork (leaf 0x1d61ac3184b) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x2023e47b8d9)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x19a2b44888d) (leaf 0x114e22442))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1ba354668c5)) (leaf 0x3d05e0b816a2c852034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1d6334658c3)) (.fork (leaf 0xee1a433847) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1f63cc71873)) (.fork (leaf 0x1ba2844e88d) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1be3746d85b)) (.fork (leaf 0x1021fc3785f) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xba16c2684b)) (.fork (leaf 0x1e22c457831) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x10616f) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x20238460881)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x16625449883) (leaf 0x13a844))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xba56d236)) (leaf 0x17a2ec5a83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(inc h 2 7 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1a232463889)) (.fork (leaf 0x10c15f) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1021e43a869) (leaf 0x131832))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x7a0d416825)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xe21bc35867) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1c22844e891) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1e63ac718a3)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xb255d2b8)) (leaf 0x1f62fc5d8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1ba3446688d)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x720dc19817) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ba36c6685d)) (.fork (leaf 0x19224444809) (leaf 0x110619268))) (.fork (.fork (leaf 0xe214427849) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1e62ec59893) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1e635c69853)) (.fork (leaf 0x1e61ec39833) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x102145) (leaf 0x2402803004003004)) (.fork (leaf 0x1d22a452889) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1de3ac6586b)) (.fork (leaf 0x16a2744a815) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xc357f23c)) (leaf 0x1fe2fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(bitC h 46 0 5 (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(prev h 0 5 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 5 4 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ca33462845)) (.fork (leaf 0xfe17c2d84f) (leaf 0xce595242))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1762744d88b) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1ee35c63897)) (.fork (leaf 0xfe1dc39867) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x13e25c0f817)) (.fork (leaf 0x15e29c4782f) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x19e32c4784f)) (.fork (leaf 0xfa1b43582d) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x14227c4c821) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x202384688a1)) (.fork (leaf 0x19e27c4888f) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x1b235c6a8d3)) (leaf 0x1722d44c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1d636c658c3)) (.fork (leaf 0xe21a433849) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1ba2744a81d) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1c23746d8d5)) (.fork (leaf 0x12622c41803) (leaf 0x10d613424))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0xee1cc33863)) (.fork (leaf 0x1e22c456831) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1e6354698c3)) (.fork (leaf 0x1e61dc3a873) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x5702e)) (.fork (leaf 0x34c3985b0ae15029c43026) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1d239464869)) (.fork (leaf 0x1aa2644a893) (leaf 0x13b846))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xbf57723a)) (leaf 0x17a2d44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 83 [84, 87, 91, 67, 115, 19] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 4 3 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1d236464889)) (.fork (leaf 0xe619c31843) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1ba2744d895) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1f23646b899)) (.fork (leaf 0xfe1ec3585b) (leaf 0x132834))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1622bc1882f)) (.fork (leaf 0x1622bc56831) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1a233c66891)) (.fork (leaf 0xfe1bc3582f) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x2023fc778bf)) (.fork (leaf 0x1c629c51883) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x16224446889) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xb6565234)) (leaf 0x2f85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1d61b43584b) (leaf 0x12781e))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x17e27c4781f) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1fa3746a89d)) (.fork (leaf 0x15a2444688b) (leaf 0x13583a))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x17a2d452835) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x12222408809)) (.fork (leaf 0x1da2f4568a5) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x13225c4a889) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xc6d8623e)) (leaf 0x18e31461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 1 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 90 [94, 82, 26] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 6 4 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x19631c61883)) (.fork (leaf 0xba16c2a81d) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1b22644b889) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xf21d439855) (leaf 0x12f82e))) (.fork (.fork (leaf 0xa212423809) (leaf 0x19222424809)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1d61ec3786b) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x19a2744688b) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xb615429813) (leaf 0x17a2d4568a5)) (.fork (leaf 0x16a2944a835) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1b633c668cb)) (.fork (leaf 0xe61ac31843) (leaf 0x124818))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1ea3cc69873)) (.fork (leaf 0x17a2744d81d) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1f61ec3585b) (leaf 0x10960b264))) (.fork (.fork (leaf 0xda1742680d) (leaf 0xee1cc1b833)) (.fork (leaf 0x1622bc54831) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1a233c48851)) (.fork (leaf 0xfe1bc3382f) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x2023fc60881)) (.fork (leaf 0x15a2a4528a3) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1a228448889) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xb7d68236)) (leaf 0x1822f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 2 2 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1be17c2d81f) (leaf 0x122814))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1762744d81b) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1ee1dc39837) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1de2fc5782f) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1de37c6788f)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x14227c48821) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1d6394718c3)) (.fork (leaf 0x19e27c4788b) (leaf 0x13783e))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x1ea3cc728e3)) (leaf 0x17e2f45d89b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ba3346584d)) (.fork (leaf 0xf21a433849) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x14624c41803) (leaf 0x10e615266))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x2023f44087d)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1e61d439853) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x6a054)) (.fork (leaf 0x1622a453889) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1f63b47586b)) (.fork (leaf 0x1aa2d44a893) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0xc0d7a2f2)) (leaf 0x1822fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 47 [45, 15, 111] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(prev h 4 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ca354628c3)) (.fork (leaf 0xfa1742a81d) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x13e2744d88b) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1b235c63897)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xd216424809) (leaf 0x7a0d40e815)) (.fork (leaf 0x17e2c45782f) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1de3446784f)) (.fork (leaf 0x1d61ac2582b) (leaf 0x128820))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x2023e4748b9)) (.fork (leaf 0x1822844f89d) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x19a2744680d) (leaf 0x13683c))) (.fork (.fork (leaf 0x101153) (leaf 0x1be35c678c7)) (leaf 0x1822e45a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1d63346588b)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x12589a))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1e634c59873)) (.fork (leaf 0x1ba2844e81d) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1b634c4d85b)) (.fork (leaf 0x2022043e841) (leaf 0x1338b6))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x1a233c2884f)) (.fork (leaf 0x1622b454831) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ae35469893)) (.fork (leaf 0x1021c436869) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xc611421803) (leaf 0x7)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1e23a4728a9)) (.fork (leaf 0x16626c49883) (leaf 0x125643274))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0xbcd722e2)) (leaf 0x17a2ec5683d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(prev h 3 5 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1a232462889)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x123816))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1b235c6a859)) (.fork (leaf 0xfa1ec3986b) (leaf 0x105e04262))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xde19c17827)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xfe1bc35867) (leaf 0xeadce252))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1c22844e821) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x12223c46889) (leaf 0x1388c0))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x11a804)) (leaf 0x3e85f0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1a23344684d)) (.fork (leaf 0xde1b43584b) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x14227c4d897) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1c23746a89d)) (.fork (leaf 0x1922a444809) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xc214426849) (leaf 0x17a2d44e895)) (.fork (leaf 0x16a2cc52835) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1aa34c4a855)) (.fork (leaf 0x1e61cc29833) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x107145) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1d22e454889) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1d638c6586b)) (.fork (leaf 0x13e2644b893) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xc4581300)) (leaf 0x1161bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 90 [89, 82, 26] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 5 6 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x19a324628c3)) (.fork (leaf 0xfa1742d81d) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1722844c889) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1b235c698c7)) (.fork (leaf 0xea1cc2a835) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xb212422809) (leaf 0xda1341680d)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1de344678c7)) (.fork (leaf 0x1d61ec35863) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x2023e47b8e9)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1be36c6789f)) (.fork (leaf 0x19a2744888d) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1f63cc5d8b3)) (leaf 0x3d05e0b816a2c84a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1b6334658c3)) (.fork (leaf 0xde1a433827) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1ee3cc59873)) (.fork (leaf 0x17a2844e88d) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1b23544c859)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xde19c27847)) (.fork (leaf 0x1622bc48831) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1a233448851)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x10210418821) (leaf 0x2023c460881)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x13625449883) (leaf 0x12363f272))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xb9d6c236)) (leaf 0x1fa2f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(inc h 2 6 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x19231c62889)) (.fork (leaf 0x10aa13) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1b627c4d88b) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1021e43b859) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x14227c1081f)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x10a16d) (leaf 0x1298a2))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x1422744c821) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e63ac718c3)) (.fork (leaf 0x19e2bc4780f) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xb1d5c2b6)) (leaf 0x17e2ec5989b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1da374688cd)) (.fork (leaf 0x1d21a433829) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x109121) (leaf 0x1ba36c6689d)) (.fork (leaf 0x15224444809) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1da3345688d)) (.fork (leaf 0x1e62ec598a3) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1e635c69893)) (.fork (leaf 0x1e61ec39863) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x610a212422843084)) (.fork (leaf 0x1722a452889) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13c848))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xc2d7e23c)) (leaf 0x17e2ec5783f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(bitC h 53 0 4 (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(prev h 0 4 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 4 (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 5 3 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ca354668c5)) (.fork (leaf 0xc217c2d81f) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1762744d893) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1ee37c6b897)) (.fork (leaf 0xf21dc33837) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x7e0dc0f817)) (.fork (leaf 0x17e2bc5382f) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1de33c6584f)) (.fork (leaf 0xfa1b43584d) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1c22844f899) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x2023846e8a1)) (.fork (leaf 0x15e27c4888f) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1f63ac6d8cb)) (leaf 0x1f22e45a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1d633c6588b)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x17a2744a81d) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x20220438841) (leaf 0x10d613266))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x20238440861)) (.fork (leaf 0x1622b448831) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1b635469893)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x5602c)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1f23a472869)) (.fork (leaf 0x16a2644a893) (leaf 0x126e46274))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0x11d88a)) (leaf 0x1fa2f45a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1d234464889)) (.fork (leaf 0x1c61ac33863) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xea0f41a833) (leaf 0x2023c4748d1)) (.fork (leaf 0x17a2744d895) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1b235c64859)) (.fork (leaf 0xfe1ec3985b) (leaf 0x107607262))) (.fork (.fork (leaf 0xda17426845) (leaf 0x1622b41882d)) (.fork (leaf 0x1e22c4578ad) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1e2344678cd)) (.fork (leaf 0xfe1bc3584f) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x17e0fc1b82f) (leaf 0x2023fc7b8df)) (.fork (leaf 0x16629c51883) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ca38c628a5)) (.fork (leaf 0x14224446889) (leaf 0x11f637270))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xb5d64234)) (leaf 0x3e85f0bc1762c85503a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1d61ec3686b) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x13e26c4781f) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ba3546685d)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xe214426811) (leaf 0x14227c4e89b)) (.fork (leaf 0x17a2d452895) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1b23544a855)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x18620c21803)) (.fork (leaf 0x17a2b45288d) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1ae27c4b817) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xc658523e)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 58] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 95] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 1 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 6 3 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1c634c61883)) (.fork (leaf 0xba16c2681d) (leaf 0x120810))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1722644a889) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xfa1d439855) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xd212423809) (leaf 0xba1340e80d)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1d61bc3582b) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x19a2344580d) (leaf 0x11462126a))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x19e3346588b)) (.fork (leaf 0xde1a433863) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x17a2844e895) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1b235464859)) (.fork (leaf 0x104a07) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x20230440841)) (.fork (leaf 0x1822c457831) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1c234466891)) (.fork (leaf 0x1de1bc3382f) (leaf 0x12b826))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x2023e460881)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x340580a012223846010) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xb8d6a236)) (leaf 0x17a2ec5a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 2 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1ae31c61847)) (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x104131) (leaf 0x1e23bc758af)) (.fork (leaf 0x1b627c4d893) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1ee1dc33837) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1de33c4784f)) (.fork (leaf 0x10316d) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1c22844f821) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1e6394718c3)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xb0d5a2b2)) (leaf 0x17a2ec5989b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1da344668c5)) (.fork (leaf 0x1d21e434867) (leaf 0x12681c))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x18628c41803) (leaf 0x134838))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1e62d4598a3) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1b635c69853)) (.fork (leaf 0x1e61dc39863) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x79072)) (.fork (leaf 0x1d22a453889) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1f63bc758e3)) (.fork (leaf 0x1aa2744c895) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x11e80c)) (leaf 0x17e2ec5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(bitC h 23 0 1 (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(bitC h 53 0 1 (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(prev h 0 2 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ca334648c5)) (.fork (leaf 0xfa1742681d) (leaf 0x121892))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1b627c4e89b) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1be35c698c7)) (.fork (leaf 0xf21dc39867) (leaf 0x130830))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x13a2540e815)) (.fork (leaf 0x1de2c45782f) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1be33c6584f)) (.fork (leaf 0xe21b43584d) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x14227c4e821) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x116a2b)) (.fork (leaf 0x13e2444788b) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x1da3ac668cb)) (leaf 0x1f22e45a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10d) (leaf 0x1d633c658c3)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x13a2544681d) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1b632c4d85b)) (.fork (leaf 0x2022043c841) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xea1cc2a853)) (.fork (leaf 0x1822c456831) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1b6354698c3)) (.fork (leaf 0x1021c434851) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x4e01c)) (.fork (leaf 0x1ca2b452825) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1f23a4728c9)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xbdd742e6)) (leaf 0x17a2d45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 5 (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(prev h 3 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1d232462889)) (.fork (leaf 0xd619c31843) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x2023c4778e9)) (.fork (leaf 0x1ba2844e89b) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1c23646b859)) (.fork (leaf 0xfa1ec3585b) (leaf 0x106605262))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x620bc1682b)) (.fork (leaf 0x1822c4578ad) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1a233c668c9)) (.fork (leaf 0xde1ac3382f) (leaf 0x12a824))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x16629451883) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1d2394718a5)) (.fork (leaf 0x16224447889) (leaf 0x11e635270))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xb4d62234)) (leaf 0x3e85f0bc1762a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x1ba3344684d)) (.fork (leaf 0xf61b435863) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1f23d4728b5)) (.fork (leaf 0x17e2844f81f) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x13623445883) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1ea3545a895)) (.fork (leaf 0x1722d452895) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1ba3646a895)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x12620c09803)) (.fork (leaf 0x1622b45288d) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1ae27c4c897) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x11f80e)) (leaf 0x2023045e8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 1 3 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1aa334628c3)) (.fork (leaf 0xc21742a81d) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1da3ac728ad)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1be3646b897)) (.fork (leaf 0xf21d42a835) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xb214424809) (leaf 0xbe13c0f80f)) (.fork (leaf 0x17e2c45788f) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1be3446784f)) (.fork (leaf 0x1d61ac3182b) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x2023e47a8e9)) (.fork (leaf 0x14227c4e899) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1be35c6789f)) (.fork (leaf 0x19a2b44e88d) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1da394668c5)) (leaf 0x2f05c0b51642904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1d636c668cb)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1e638c698b3)) (.fork (leaf 0x1422744681d) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xbe16c2784b)) (.fork (leaf 0x1822c4568a9) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ae354698c3)) (.fork (leaf 0x108a0f) (leaf 0xf15db256))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x5)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1a625449883) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xbbd702de)) (leaf 0x17a2ec5689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(prev h 3 3 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1b232463889)) (.fork (leaf 0x1021842f859) (leaf 0xd259d338))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1de3ac678af)) (.fork (leaf 0x1b62ec4d893) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1021e42c839) (leaf 0x1318b2))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x15a29416825)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xe21bc3384f) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1f63ac5d87b)) (.fork (leaf 0x14227448821) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e63ac71863)) (.fork (leaf 0x11218f) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xb2d5e2ba)) (leaf 0x1f62fc5d89b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x1ba3446684d)) (.fork (leaf 0x102169) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1fa3746d89d)) (.fork (leaf 0x15226444809) (leaf 0x110619430))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1722d4598a5) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1e636c698c3)) (.fork (leaf 0x1e61cc31853) (leaf 0x12e82c))) (.fork (.fork (leaf 0x103145) (leaf 0x640a813024043084)) (.fork (leaf 0x1722c454889) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1aa2744a815) (leaf 0x12be50278))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xc357f2fc)) (leaf 0x17e2ec4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 125 [117, 93, 61] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 0 6 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 5 4 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ca35462845)) (.fork (leaf 0xbe16c2781f) (leaf 0xced96242))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1da394668ad)) (.fork (leaf 0x1b62744d88b) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xfe1dc39837) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xb613425843) (leaf 0x4207c0e81b)) (.fork (leaf 0x1de2fc5788f) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1de33c6388f)) (.fork (leaf 0xda1ac2682d) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1822844f891) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x19e2bc4888f) (leaf 0x11862926c))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x1ee3cc6b8d3)) (leaf 0x1f22e45a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1d636c6588b)) (.fork (leaf 0xe21a433829) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x17a2744681d) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1c23746d8cd)) (.fork (leaf 0x14622c41803) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x2023c440871)) (.fork (leaf 0x1762d4598a3) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1e635469893)) (.fork (leaf 0xea1cc31853) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x5a034)) (.fork (leaf 0x1111a7) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1d239454869)) (.fork (leaf 0x16a2744a893) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0xbfd782ee)) (leaf 0x1fa2f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(filled h 25 (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(prev h 4 4 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xe619c31823) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x1f63d479873)) (.fork (leaf 0x13a26c4a81d) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1f23646b859)) (.fork (leaf 0xf61cc3585b) (leaf 0x1328b4))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x720dc1a833)) (.fork (leaf 0x1822c4578a9) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1a233c66851)) (.fork (leaf 0xde1ac2782f) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x17e0fc1b81f) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1c62cc51883) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1a224446889) (leaf 0x139842))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xb6d66234)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1d61b43582b) (leaf 0x12789e))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1fa3746689d)) (.fork (leaf 0x19a2444688b) (leaf 0x1358ba))) (.fork (.fork (leaf 0xb615429843) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x17a2d44a835) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x101147) (leaf 0x1322240c809)) (.fork (leaf 0x17a2b45282d) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1422644b889) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xc758723e)) (leaf 0x1a631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 95] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 1 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 90 [94, 74, 26] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 6 5 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3d540d28f56854b218443588ac85471db43b58182853b23ac14e429f953a2afa14ec8e9030508061008adc853703cc08b8186853322e445d8af2852f2a0c5428af2852b2094454428d924e2e7c490428b9ace0a346b44289833612dc101428791562e544544285903629b44e2415382a62b8a141ca15145e0a0642289fa84ff061c1378823116102be05785f115c509f656e819b096e071213cc19b089d07ee0fd8adc84e31e4c137c8bd116e061a134c43504cf148427a425f925a097a132c96512ba2bca131c40707da09861c5838d0301054e0a9890304bf24c40c340a181421e1a12ec52104b702dc1394259828a051c0c24257919e234c0c1415395c623fc0a9890284ab0e0c1bf818084a72b5c2088251813e041a0f9c32103e5093e56b8411015e041a126c389070e0602125cf771f0d075e0eb8dca8493075c6e4424783ae371a122c1d71b89090e0eb8dc2824f049c6704241824e337a11fc12719b908f60938cda8477049c66c41ab8356334a11cc1ab19a108ce0d58cce846306ac666422f8356332a0d6c1ad196908b60d68cb2845706b46584229835a32ba113c1ad195908960f18c4c8437078c625421783c6312210ac1e3188d08460e18c2a8393072460d420f839230620e9c1d31819079e0e98c0a83632ff40f381b117dd07de0f38bea83eb2b542d641f387fe0fb20f8cadd0e622dc439741ef8e6a1b3c38341ed8d3e1a84579405780ae06020f2c13b15b1075e6df80011b81071e46388c915e507160fb8adc8367027c04c41af935626b40c141ad9952063c65541ab998e33240cec19d15c906a665b8b2f1971049e66a819f19ad045663e811518fd002e0058c8f18fa31fc0d4800b03ba078c6478127187a313462f800b192231d463441a998a22c9c629412798fe31f46198b1d1869002e0f6812703c6313c0ee8c4103ae30c40e48c21035a06ac0d781b3038a06a40058f851f062ec2005c00b177d06a60d48bcc838b07145eb41b383662f920d7c1af17e906ae0d58c04835b071c609412783c607740e181c903a6318c6328c5118a6313461e8c3f186630d46168c1b181a049c0d881ad17da2fbc5f48bdd01522f6a093cbfd17ee2fe409381e483db31e463441e783ce2f640c48bda83cf06b45ee41e58cf22b620f1cc43032e31120eec1c303ae30ba0e1c1dd03c6070c0d881ad17fe30045fc8bed17de2fa45ee80a517b5078e0e98c0e83bb072460e41d783ae074c0e38c1083af072460f41d3980e000c60441c9982a062c60b41c78356070c60141ab835e06ac5f941af836606bc5f141b3838a06cc5ea41c5838a071c7c18f81175d071e0058bbc838b06a45e541c3835606c45f841ab835e06ac5f041af836606bc5e941b38366070c7c08f7f1759070e0058bba836706a45e441b1835606b45ef41ab835e06ac5e841af835e06c47bf8f7d175506c60058bb8835f06a45e341ad83562f3c0d681af1ef63de45d341af80162ed20d6c1a9178506ae0d581ad1efa3dec5d441ad80162eda0d5cbc503532b4c5e0400b959e2eca004c00916ca002a0d3c00916c6002a0d2c00916c2002a0d1c00916be002a0d0c00916b6002a003c009168e002a002c0051606001a0cfc0051602001a0cbc00515fe001a001c00515fa001a000c00115f6000a0c7c00115f2000a0c5c00115ee000a0c4c00115ea000a0c3cad515a22bba0c2cad3159e2bb20c1cad115aa2baa0c0cacf15a62ba20bfcabd001505f655d800a82f72ae40054179956e002a0b9cab1001505c6549800a82df2a34005416d9516002a0b5ca3b001505a651c800a82c3267400541599076001a0abc839000d055641b800682a720d400341519066001a0a7c831000d04e64168006826720ac0034131900a000a097c7f5001504b6379800682471bc4003411d8dde001a08cc6ed000d045e375800682231ba400341038dce001a080c6e5000d03fe371800681fb1b8400340fb8d7a000a07cc6bb000503de35a800281eb183400340f38c16001a078c609000d03be303800681db181400340d58c06001a069c601000d03462ff8006819f17f400340cd8ba2000a065c5cb000503262e48002818f171400340c58b86001a061c5c1000d03062df8006817f16f400340bd8b76001a05dc5b7000d02c62da8006815b16cc00340ab8af2000a054c577000502962ba80028147001c2b98004813b001c2b88004812f001c2b78004812b001c2b580048127001c2b480048123000c2b28000811f000c2b08000811b000c2af80008113000c2ae8000810f153400440858a920022041c4d100110206218800880ff0c4c002407d8622001203dc30d000901e6183800480ef0c14002407586020012039c2d9000101c616a800080df0b3c000405d8362001202dc1ad000901660d2800480af05c4000405582de0002029c0d5000901360698004809703440024041819a001201fc0cb000900f606480048077031c0024037818a001201ac0c3000900ce046800080630224002402f81020012016c07f000900ae03e8004805300dc000402780620002012c02d0001008e0028025000d00860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0xdd46f9423d86e63802119c233047a0d946f1423d86ea37c2119c3731bfd075e0eb8233072a36ba119c0071b7908c61248231072a36b2118c0071b7508a61238229072a36aa114c0071b7108561228215072a36a210ac0071b6d083e107823f01be32fc119420f99c633a20fbc1f7047a08c41148cbc83ef338c67341e7842a0d741b3820f03ce07dc1bb446d8db22b7a231c05115ad0e862908ae482eb063c0df819502e90df620183a08503285414040d995c21f9c1be40998316036405b809888bb2b84554837c853f261c4c8898f06060fca004c009053d07be0f78ada88b306b43f8426984d22b9a20ec4bb0012107429e854e88af2b7c3c78b770f1904fe57384fd16b213e209dc13b027d035e0cb80d688ab1cac56e44538e622b72228c4f515cd113e27f8ae6889b113c572444b8f162b7a224c78915bd111e3968adc888b1cbc56e443b8e122b6a21cc0011011068e0d18a3c8867001441f41a7834e152a085c10b15ad10c63dc8ae0885f1ed4570442d920a2b8a215c90115c50b7600082dc8853240c5714427831e05d21dcc3b915c50ede1db8ae2884b062c04c4105820a2b5a087c10f15ad041e0838ad68213042456b410d821a2b5a01cc189007107f60fe8adc88471144572441988b22b9220bc45715c9102622a8ae483f307e456e408b8006022a0ecc1d915b5077e0ef8ada83c3078456d4405833a2b5436e4401831e1b021f3c70515b50f963838ada87c71c0456d43e1834e2ad21efca5915cd0f7652e8ae687b7295457343d98f762b821ebc78715bd0f5652d8ae687a7295c5734137826e2b621e8c4f715cd0f3e0c585d6879b1a2c56c43cb8d022b621e3c68915b10f163418ad887871ef457043bf8d0a2b621dec7b715c10e9e3d98ae0845700242a7421788ba118c57841d3943e0c2c4e2405180a2165456d40df8456037c64e8c9f192a324c6348ad7029a31f46418c6d03a631440728c5281bf085c63e83a715ae31a463681d318a2037c62943b59d020bac74143b38f6a2b820edc1db15b5039e07480e703010a26206896307dd00c668b873d1a3100b6018802d051104f609e8ad88763062442385a50af50dde1bb8bfa842f085c643436d86da3d2a1d7c36d1e910e9e10b8c8886cf0d9c613435d86ba30da1d2cae3103625ec47f43a195c6103440d890686d338bc1b48e30873f3a044998e82873b1d2c1108187072f00140c243959b4a06b46d143939aee354c6ad43919c5e22fc718438387d62c841fa437f8fce1eca1bec62d0f650dee25c8ae486f3066c22b406d80da16a456c434b941e0d12161c5e912f609bc1a5818683ff07fc56e4267925e24ac579421b91a22354108c26715cd078e56b810f160e042a0eec4bf037212520e1c8530b0a21f20d6cae1035a0b0c3f58adc835b1fbc56c41ab878624cc57141a988a62b92093c1890af504564228a0d1109044e56f878f170e1e2a075c6cd0f0d002e0d48379024e06ac0e48cc5035a086c108800b038607740f18ca51926329c6288c69022631446498c2301d62b5a089cc2b187e04546298c51192a324c6198c35022619cc56c4115989a30ec6258c6118ea045464542118422316c6348c70843731a410d8c75191a002c653437999c633b20d4cd0119fe0de467781a919e10de60e48cc104720904116cce319d507261168379042e32340e4821b18ed0de66518217190e31f463f8ca1192a2cac6494217839231c463441d38362315a0e4c1b1042231720d8c21706f20dec0e481d306ee06c21bdc36718510de61ae8c3886ef0ddc56c8bf70b522fe21bbcbf700da2fe2003cdb1000e36ca1bacdeb000a37b21b9cdf9109237ea1b8c37115b23aec2118ebc86e33aec4ca8ebc86df3c945108f2286db3d1c1858f4486d73d9c0d38f68844b3dbc0048f7084370844630822506ba077461e421184360dac1b3821086d70d7461d436798462b7c61280af15ad0d966ee88291bbd0d8e56f8a6f06c31b543c3435d986602e461a414f9c5238f471f8e2f1c62388c5a98e1a8267053c09989c2869720544424349916622b40a7859d030d0d164ff8b9913f10d0e3c68ade86831b543c6433f941e27f219ec845141a27f219dcf0908c23c2a063cadd0e5603fc063818686732b6406a80f50d050cde18d879505310cd647e8ae286531e1456f431d84462bc207fcadd05f603fc395431b8f2e1e6c137431586fa0ddc0c2431389f62b9a188c7e70d010c3e4d189a503050c363818ada86172a0456f43098f8e1f3456b8adb009e0422183c19904e50c1642b885b03050c0e06e8ad880db16ac0368adc86031114221818081a32b6434280d10d010bfe47f8ae285fb283442689f885f71c9c56e42f188b22ccc22942939ace0a4c6b442ef8eb21d5457942ed8e5e2db439642eb928224ec0c342e9966207f2172cd1d1a650b7e4948b79124504fe09f8ad885b71ef457042d9920e2b8a16bcadd04022ccc0fd42d59e66068c79a414195b20adc0a042d382822b62168c187102a241a09dcad9163604ea167c3ef16aa0faa05cc0b90bf62b62166ce531cd10b2e517884505550b2676481a11d950b1e5178a0285773d4415d42c5886a13d2160cb5709f90afe47188ed07d506960d28f5a857706947ac42b59046249a159ca2f13f50aae4fe8ba513f50aa639b873b15e50a9e49e8af2834b)) (q (ReplayFast.packedGroup 6 0x1cd40c340ed8daa273a067c0ed019e0f122e2cd1704323462125c0311a0a0dc20d8cc69036105ae0b58af283cf092c02881e68b87383c71145c19a2e1d4c68c45bf9e12277c785402f821600bc083420d9a2e083468c4557917a155a2bbc1af0aed16f657281a91696105a2ddc9310bee24922dcceed1df916de11682408b5b26ac2d645b590ce0bfa004ca2b001116ce50a89f88b630b6407882fe8b5b203c21c45ab898e2b722d4c32d064e060206bc0b501ad16564568b93115d164e2ce88ac8597285416545919a2e1d0c68c458f80be07e22c5cdcd103a373a2c4ceab082a3ab22c3c81b139d160e6b387991ad10f7e1ea8ba507bd045640d81148b03178c0c1415d992a324c0ae857b82c606122bcc119068515de0c186c5080115d6187833c8ae739e4747409b813610922b8c06909f915be1378187104622ca2b6c40307d902fe1f180bf07c915ae5c1830c8ad33c047884567883e0e0a0d5c1ab0309159679584c71e59158e25284a3034a0ebc11682bb048115864128811134610e22afc19d089915761f88b4f07d9156e6a38d5a8aaf155c5c9859f145e22ba2acc87f171a22022abc59f145e22b22aac5e3079d154e1378187102e04522a8c5e91211153e07e84568a9b208c0c3454b944a2bca2a4c25f030e208c4944547938a04644e645458afe049a1e6c3cd16f20efa29bca0d10360b4643e80c11109054e571815304be17a4168453182b22732297c5f9079d10b6571818704be17a42164151830e05640a889c281df0f5c07783428a5b2b8c53f83a48a571f1c16d452981c2038c0c0404b80960104086452381c2038c279451d824e060a28dc237046a13b228cc6d313be270a0b6c7c70f7d059e0b68af282cb059c0b28af08a2f06ec0c040c7915222b409c80c68a2316140934441935e2b9c2208ae48a1f06d4213450d945e27da267cae30bc629fc571881b099d142e4e689cb102e1b4c0c34155939605544e24509902210e2218cadd056209f2174c1ad086107ee56e82e903f514165078a0285630ac415c8af089ff0b8c16e44fd8086038c0db803884a71f3456b80e104a513ee11b8235030113e60d683a689ef1f943e0843089eb0abc21844f3887e10f40c041d983b22cdc0ed4205840a08240c242f185e22b92278cae714da26841e94045808a070401c44ef8c4a0f3a20ac41512f62b8a276c33106660602275c9a71352060a274c9a709cf209421c44cf95c6258c17f44a195c21f1c1ec449b95c218c41d3449795ae043c58a81088923029c085448b9dd23bea123cedd1d62091a244ce871d35121e72e8e7688ff3974738447b9c6a392a003c0071c3d11e67058e1e86e7382c712424384860dca23bcd6d1b0511c66a18d5688df350c6ae424d849a34ca113c2271a1d0e5667a8d0e86eb089c684437199ea34221b2c37106ca128476f437186e23baa1b2c365048e126c759436586ca125c74e436586ca1244744436586ca122c739436586ca122472f43658466121c7264233842a0e5471b4215800e0dd4710400786ca085411980071ba90d961b28e0c842b11bc10a847f1b3511be1ce847b1b090e761bb84791add0dde1bb84771ab10dde1bb84711a890dde126846f1a69093611d83771a3d08ee113823b1a1506ce0c58013049a06ca113c22f044e33da1b7c743043a0e721b6cae10fce18a43d9436b932e16c2179ca890dbd07de26782f2836306c464181f706de326a117c1b1045e0dac64242d585aa0db2252c4a506d913967838f1689c73c1478b44e19e0e3c5226fcf051e2913767728ef689b73b9477a44d99d4e0d7226bce7f1d29135673e8e9489a739fc74944d19cfa3a4a266ce531cd5132e7158e40899338b472044c19c5a390a25ec2451c2d075e6c781d6897736440eb44b99ac635e2257cd651af512ae69d8d4e8017002c69544a9801634a20d8c4a903623162254cc5518dd08967af822484833d7411242399ebe3d8a116cf5d1ec5037e06f8d12841f037c688400b81be002c68a41c9841e33e206fc4a9045a090411c80df0392330a254c20f19f9129e1078cfa844b3d8411241a59ea606921b6cf4106d90ebe79f83ae85ab3c8416a44a59e3e0b521b3cf1d06cd128e78d836686e3128476d435d9d720d72124ceb704910b2675a82c906e23b0a164c2c91da1128624d84a11d5e0dc475f44a185923b3224dce99092f3a14248ce6f0917396c244ce49090f38cc1cace1d06eb0d9470442459bb6091211fcdd9047d08f66eb823c86e7374c1194365800e0dcc1ba8dd106ca37821bac3751bdd0dce1b98dfc83af36840eb42319b3e08c2114cd9d0451090e6cc8214800f11fc12180071b2e0e546d34007800e36d223fcd8108f735ac23ccd5508ef3504238cd3108df346c1bbcd070477089c679422f993207da113c36f06ee08ec1178cbb192e089a1bbcce319c90dbe640836b98aa31aa0f3cbe903cd092e5f381e6844b092c112836b1ed908961128f748497092c1b7836b1ed50dbe1128f7285ab0b54798836f1e510b5616a8f3886cf0d9c797836f1e4d0d9e16a8f3686bb0d741b88ec686bb0b2476a424984920dc4762424985923b4a123c24706e23b02123c2c91d9d0916122824706ca37a2123c3751bed09161b98e04847f08fc12283651bcd09161ba8df4847f0dcc701423d847a08fc1b28de4847f) (q (ReplayFast.packedGroup 6 0x6f403346b1938e2e3c4e546af8eca2b7a356c6250c52060a103c20b040e2bc2355c91f173a2482354c991130e0fd2350c95510920fb234fce651e2239e47808e8f0d16198234dccf1072a2b6c6908d23041a340c1b84699873e3a2a153c935054d1a5e47889c4895f12bc6a98d5e8d0b29bc4e2417d90be27e20b3c17d02cd19ce2a08ae68ccf29fc56f45d98c4a18a40d7458b81ca10ba26dc853117628942d1859489b3010c56d81890072060c02885d8857b136415e435d86ba0af211ec35d09b508a6114823c841f083c69244dd81be349a15ec2bd09b90b2615e8ef2848b0b247438ea0847f08fc2c582451c3116b611f8e148a7b08fc70942c9859214f2124cea5049116ae51a85aa855f16b41578ad68b5b2b6c3ec8ade887300543424091812210e206bc02101ad0dd6048837480cf036c0334561909a16b2295c84d0ac113de2958ae089df13dc57044e991d213a2192c7610bc613ba022c32500890de6572852106f106ce00681b28a270c2c289456380ca19ca0a5c43d029508864728220862b230418a88c30ac518862c283b086773c24785833b0ccd10a62148ae28be7188456e4009931a00222edc7610be6176c27746958a820c2c51f831285cf207456782e6872b129c1ca449189222b5a09ecad9016a04f2349c85f10ba060a348c98f15b10f5653983d48d1f1d8c1e9468d903629fc484468b9d460922344c5a705f51a1e03480388d0b13cc2e6468391a22b9a340c6cd08010f7e1ef8ae687c329f41f0467f883e0fda33bc46307c503960728ad68ceb136426d467381b606dc0214671847618ec172820d1a050f261e4839f15c519be56c813d161e0b4a336ce8b0cd714f474f82c88cd3275478545c78e72171a30ec123030d0f2674083c91d0517fe010801f02ba2b5a272cee71dda3c0c27284a5034a17fc15d83af0c3a128a21cc30f102610e2244ce2f16a638c2123c489048d188e2d388ac870f188c56b43178daa283c4e242939ab635c2117cad718d208ba01bc03704090a2e149828b15e1035e12c80d685c7113403c8416842f2384472818282970e1c17183170b9905260a4814b042e0962333c46715e119966b3862b1ad1198e7478f111d463c041248661857a3bc232fc7cb14360f8232ec1990b79196e57284b7082d19662348ae48caf18c431781828cab2b84318813a8ca71f1c1eb464f88da270a09dc64f15c10186030813a815f02bc56b46518bda000c0c2464f8f8e10ba326c05f0309192e08084468c9309ec58d82768c8f2b740fe8b0d03fd191607785ec8bc3060c27585e08c4f212c21c41e583ca2b7a297c2b703890d8e56b87c70f9a2b6c024810883cb1d8c1b1403783ca00dc09b41f38a7e07ca168c3911c71055e44282d102ae061a110c6270a5d00fe083803f0211087668b8d19043a08840c246438b4e0efa302c14902962bc2301cadb0daa283c1f1422f836208bc0a68c7c8c0309542b645658c52168c28841d39022074a2b1c19f030d14262a083d886eb13ac284424d8aca3c0c272861d0ac5079e3018d0315ae079c634837515ba0b942f8824c8393180c6828add15b633c410681c91a1a34822c4c5650ac513662c484d8848f18142c4824686cb180c30285890c02162c1b28efe8593162416444a78c06129a121c58b048508f62c5823c873b180c300839d1b1108fe2c5823e897b162c25e420f8c06083a320c6030391089e3008603044d037e30180de842b180c2c586010429001e30086030b16001a1bbc6030c020dda119c6010c06162c1198e4a8c7f180430183748c7b1804301839d1b0518ee3018601049908ee3018601047508be3018601045d06c63018601036112ae00584aa894b159425242d58aca0b521b3c56506cd128e2b284a289bb181426e44db8c0a136a124c58904910d762c48ea906b914f63028ee0857b1814771422b8a4a12cc21082bd0a7a08aa31cc199084d18de570836d0fce060c31283a686ff0dfc5704635833609ea319c3931a7a351a315c79d0f32061a311c10d160a042a214c42b171a10a2310c1f916720802057c0af15bd187e18f8323030118767898ef91df9186e78485ed1e151866300860304760b9412680311a09185e4c3895a8afb165c2be81268c2b066c0ff42a395c20ef41ec862905450da61b48e231c0e383a309c1a5075e0aec2ff46119082211c0c1460f87ea157419385288c1b15045738aa715c1182e2358ae48c13283450045fd8f8e2b7a254c81313890b3e4c88987059d002e30184a90c12340c30385fd00151826107800a8c0f083467746059dae110476c4603996e11b465c456595ca3cb42b285d08c03079c56b45898b122b5a2ffcf65044917f60e480de8bf712d424a45f1806233c22f7c4b5089904e609c8157124d17b64ef89dd030d131e26384b713f517ae26384b71401053664a814d1925179e20183f68bcb1b4c2f0c811138902a606580a90305019e03380428bbf2a944d08a608087010c01c45d98d920f8a2ebc1870a16205c0ac88848bab2b7451785a7018d174e25b84948ba328bc56e45cf945e169c454457783061b6c2bb411787ae045c22545cd85f20b722e5c0470071172603f83c90309140634d869915e507be1bd88ac81e7148428040b395b61cd436781ef16d610ea04dc0b30135034e06980f30789002654280088b8f) (ReplayFast.packedGroup 6 0x200e345866b06ba09323eacc9519261f540ae480188da272a347cae7154e1a3a3a1ca7315cd001600286ba851f359c6b4828f0e8504de15b81368fff31fc1c242919ace35a43328291051e0e5a3fecaad0ff721643ed47f985923c020fac06d03e905ae7178e310dc605aa3fbccf115b62b74682820d0fa50b46168878c8feb388c3eb47f181ca0e9a304caa70b56268442286088fdf3a3c730868b1cea0d743f5c66d04991f866c586f68fbf3c243768f0a8fbb34843c447db93f62e844fb47d986de34623ebce390f191f560cf86ba8fa70dc417247bb89ae3a3c33a868b0f75198e71e84d10f0e19d473284df1cf2198a3e8c2e51a911f3e3f386888f9b0b9423847c99c22388a3e2ce231cea1f0e71c878d1cc1198e33184dc8f7f39d433647bd9b0e08a23ddc4df0cc215a62b484dc8f73110419e40db9e121ddc78540658e0a03ba022c06501b601123dbc6ad0306168c09347a3903628343d1431b8ac60982138c31b04e11ed60d683a68f671f1c56f47af92c6213c4ad43eb84c20faa078c407141a29fc296837d0bc61c2407847ab8d5a0dfa3d3c183064b17e4192437f8fce0dfc5c483bc8daf206c5068a7f1389030e56c8add0186169c4c786d68f471b4c4e747a188f211ea3cfc93108511a3e5738a730d1d1e6e4278a0286c32b7c53f83608f33359c1488d68875f39b41cf83ae8f2f2b845538763085d1e563a881828a93263c2a44793918222aa3c8c19904c11e3e40d83348eff2b84556842e87330e641d487808eb31abc21745f19a0617c456e43fb88360fec1f740eb94fe03aa2f8c63f0be1139e40989a309cd1d4e40984e6875f13441d7867509bd1d0e14881848de728344228a028be30b942f88384875f386c708814f1c461e1c1688e65075d1b7e0ce877e8c971d0c3a5818681f3047432540cd95b2033407c86f2875f39e43c68e8f1cc20eba066cad9131e2b742d383cb019a030e18286de816302c406184548e3f065c0c346df95ba169c4c780d10ba919c6003847a8b6f22bc5b788b282d723040c3416182c205aa1d7ce750d163a2c330866b1e023bb47888efd05aa3c340d283670b6e0aee1d782ba849b1d6416486df04990e163a9871f0ce1075e1c2875903ad13963ac84e48c331d6412641e78e3e1d4c0f345898ea61c7c30c44dd8eb216221b2c3850ea61c7c26e836488f70e1423d439d8e3e1d4c1ce44cd870a1332166c3850599089e38f8226842b1c7c3a98214800f1c7c3a9800686ef1c7c3a983768c7f1c7c31f463d8e3e1d4c31e463b8e3e1d4c31d423b8e3e08ea0d8c71f03610b963a982e489571d4c255400b8ea6002c69d8d50834b1d640d242bb8eb20aea3c6c3851c9d1e2e3a98d388f131d4c69b4787870a3942163ca0d154e268442282c68f0b263c2ce856e8f0709bc2ca4337931e168c4544271866e09c414c478195ce113c5a183d08eff2b743f385a105f51df61f68b2507e9011e02380e88ef3263c2e742338ea60e1438f821508f6122411946138eb20b5430947778dda065c2f647758e0a13da3b9c46d138e2e84327476d941e27e2342c6cd0d091dae2d380d1018d1da60c387678b2e15123b2ca0d134227e23aec05d03091d6e40d8702831b06340bb84268913122470d475995ca3d342938f4e870b39141c28e4511aa391a1c2cae3070a391a3abcd61072515e609685788eab1504217429b87ae0a6c22547539a5a1abc69746339aa6357c3194751811a1694393474f880e1caa3a6c0e715b11d1e3308f0084cb099416c4733942a27f228bc1bd0a2d11de23b82428e63359c1478d688e5f0fcc5a883f08e5b107c06e83ee8e57107c06e83f28e531c7c56c8c7f029a08ea393c3050b291c8e1c783ea845f08bc38fcc5101ca314a370cd491ab61b82357c6af15c11c6e2d3898f11691c6629e8e268c4f2384313470d880603741f84709909a214c0c14707941a2732382c75f0ec2060a381cae312c60b62380c9ff173627f237fc1bf0382098237cc1bd0376098234fcad7028e125a18ac2291ae2361a118ce2f062a38c202dc05b030908a626e822883af13742578d6103ae35d425e8d8b099608c4166853d09a2389c33a8e3d09be394434f85888487137412146f789ba08c225dc4dd09751bd626e81d6842b137410a400789ba001a119c4dd04650f3e05783cf0ed22b7a0f7c4b503dd03a6074806500711b6e36d840102221cca0d3c507034d125e56b8049092d116e0cd845a87b7238c1ed46f395ba169c17d46f1934a1a02377c9a5069503c607888f911ee055a376c6590c160612375c62b15bd1ba668b875b1a311b9e2c18ade8dcb2b742d387e701fd1b8e71788c31c611b866b98d3d08e11b7e7738eec8ca3182c328461d817e18741f2443b88762dac1f245bb835a0f2a2a4c5bb0a911b7602081848ca3196432846d980b2106236bc5f9079517be2f78ae48d9316ac13c466f816a19ba363c7c10fc60f62362c7670ed2060a361cae5098a09e226ecd95055e364a06fc4dd01be1b0468640df81be3492360cd171a32341459e8d028b5716ac57246bf8a7e1af61c0856c8d771a7435181868d7320942d1818280ef01d403b83b680ff01fc03d83b684a32b5c0c0852904a11ade17a82dc858b1d8c3b28ae70a420e0429f82c48d6b2b6c3e386028d6720a417c88a884f32b94290827880cf)))) (q (q (ReplayFast.packedGroup 6 0x21142ca47958b4e0342205c6cd0f6d0d1e703804f068d0ebe42280c685ff395c333881b074a0bfc214892d125e33c432080df1a06343456e864b0fba3534634822f06e20b946a48d610726002c25783911c362b8474b8adf1a7a205437b823f0996102c56c8c7f029a03741bb83ef1afa26443de85ad058e0b344bb8add1e7a1e542cf861b0cca11dc7738ef9075d1e564228add0c12165407f87e90fc60a62205c845018d0a2e04184b5073a12cc256848306f6121472b8ae115ba34f41638cf10c82037c6a58d031a1a31a411783710f12351c6b08393001612bc1c183911c36199c5708add1d2e35f43f0823f09961e1456c8c7f029a1df420d81e70816101c1be828b1c0e24b440a853d0c961ef41bb8477059a3cf477c88450aae186c77383ae8f0b2114063cadd0fce263c2d380c68e4f17a43cf43398672033c21441578b62055c16c45dd9262177421446e19d16092233fc0dd0cfd1b7e2d68e268d7308dc04c439d81062b841bd839c8d1b0ab40d3455192621542304c26f0ade167c2ca439d908628345568a031346269441d43998c5e0c3a1a9cf3d04990cde11a8268829f08dc13440c3823a097a043c22d0481020e2418f1915ca16ac4258a0d10362b845568aa10c122a6479e8521108a27f422089a3134a199c56f808309062b94570884b155a182442285ab141a27f4220808707020e642ae8211046a0d4c56b4087898a2b7422089a3134a2b7c3338521103616ac04385ab155a26942628ad70cce2a64550841f0e9e03741a8872d05120e7407881150f5a1e9443f408795b20c9435687e703061d9c2d086df01fe14740a9825f10da10ac2f481870bda208c21940839c360e443938381073208443c08235046e35f40618cf10c82037c0058d3d1a9612bc1d68ee70702354c74b839f15b61df430f8e070472132c56b8c69105a053406e822f010e21ac1c38e6d072a12c404181251a06345c63f863d0fba0e1423c86330dc211ec3f082290a7a383c0a78839099a1eac73184d11105030e56c8325066e1ab40c180c30f6e20a435c876705e2165428c887310da154c12f85e90d191c9e56f8667103616ac3f28cf115be31a4117839515ae395c1c88e1b1aa63cf474b839f0b56190406f800b15b605343938cf115be08bc1ca8e570722386c3338d531e7a3a5c40d839f0b56190406f800b0aae1e542c1859109721f746a686331a7a351c6ad8d710dee08fc2658d7d0f7a16b43c28c69045e0e543ee8d471ab635c43de8ad71c1e3844703847708e20b9439483250b4e1edc43985948f0b39b43f7472795ba34143fb820d0fba35f46a686330dc234f43f087bd095e11c411f85ad0996221c23b863d1ace35a42c18c7f04e21e743c283250e4d221e7088e6d0fdd1f9656c8325066e1ab44c781830f6e1ae426d859510da0b6448987e504cd220e73c8e750cea20de7478e8b0d1620da3f2c7e5079521fe3698271068521ee05881868f2b097c21585e90bc609bc3ca4879925e0a62296c12313850e764d2872d073a14b42f1830e873b037420f881b141a1cb414480f1073a21f243bcc950d76324a1a9c52306a51d0639f874115e521d65ae83d089cf13f413140c395b2030c18284e70d591d464d1875090d7141c1d4486783620dc2432ce2710c338f43c5485b9cda11fa428c38107ff0ffc3be484d84c208423f7ce271c7a133426887ee8637037418d83ec820f013c203810682cb32540b28c92909716ac42287da81d72b7c3af80ea8dc71f5c3c686e308f2199423b484184920d723f7ce230f161f5c73c87ee906f19ac1264483890620da245cee7091520fe703883887532b5c1d483ad0a0618141c34825904a158241ec595015a156241dc6570c1d087e68b821f1a3120e61b983910fad20de2a085ab108a1f6a41ac23704b920ce56c80e506fd20c6498892684bb0adc12e47d98fb2345a3c3cf090ca23c2a325cd170c9634622e6c2c909c912ee1c585cc847f12ec11f46f58dea08fa25ec4bb097908e637a84bc834b069411c422d834a08b2266c78709991eae3c38e668f171e1c732420f841e1e2a06fc0df0f151bde6c686f68f13348c3c446c58f562b82348c963132225ec1f88ad701ba1a422bbc6c50aed1d4e357842e86ff0dfc5704751919e1d4a044c0890ea1024604780908873004421c40d7803e035a1bac08f06e9159642385648ac323742b04801900218e22dac049028e082402f808a848716d4121482f95ba2b644c785a70e361b94068826e905b0e043864337866e1e9a307c9630c2d018656c814700c10d4e07080e3164214a42d4826105ba0d4c307415d8d9a203a002cc95192600140ae454f8702100c2ae41018202153a415c2af085d011e191804681d703ac56f4827846a08dc30f4821836e06d40c0463d8c7a090a3a7c319080e1d3c40fcb590e59011e0db80468beb09cc01d827a8aab17d42aa48159aa61b82409ce6d1ce9030e56e8ad90fce030a1cec0a501fd08a61ce8228901f283440d89c48f5f26243d7480d917a167c45a456989be15a2405c2e508dd16d631e8d3c83c321ac2da41df83c22c140ef41c983921e2206ccaad01b11a6e34d8788901314245bf87548f1b38ec3c6480795be1b4c4e1812d08911b7e2d584c50dbe16f2347cae7035e1a3a402c62f0d250d1e203834684672b74682820d0465) (ReplayFast.packedGroup 6 0x1e561858a6f0f011e1650689f88eb71f74018869a8ea7340c56e8adb19de00c43e946d98db211323a4c937127e2bca32ecae50a42197237fc5c50f791bee05783d68da3261c14a4697843207e22fec0af0bfa0f5a25dc2b70975191e56e8205030a064432340a7814e0e1a337c09f070d103e3f187e904cd0996133826482b703bc2bc8186820b2b5c053840f02b60412309c4a715ba3414686866e8c1f0c143db41db88da0abc02886fb03b5171611784a71a1a1f7440a448b9e22128c2454581880619fa2b3cadd03fe0b8c1024539941e27e20abc97b0806055a28fc6cd0b01145e6a9863c826f2b6405b813683bf077c56d44cf8842106c10340e9830213b407444bf95b231fc0a6863e895b381c1bb448b85aa184c15d8481010d119e220880e88732b8c46d84ce881b103456b421d9a2e346410e8adb00622b742e2846680b3017402c827481231c24048818283cb122c78741dd8a2e127c24a4039865600e20e1c8430c1d070629f856680df14e428f82288073283c56f803915ce1d8c3e381e514fe1b5421c89a10d2e0f4a01cc039086a2b9201cca0f00de070401c8ad90a7e2b7c15b86af14fe1b5425f881b13862b941bc82c50afa192c10d81e7007619420e0cadf0f8e10e41b085e30382195418741c195be1f1c1b08ad70bc600e456c84390e9e14fc20f858b10360a240e1406f941e2b7c53f86d51036271201ccadf007210e4241403995ae01bc56f832515ce14fc53f86d50f8e10e425f881b143e270c4e28ae508820704134837907021bfc01c851913ba079c3848187095a0c3a037cae70a7e0e3c46788d315be1f1c0378a1f03ba2b92367c2cd09a11b2e0dc8677840a080a32dc52907d918762f183608a4b1f1c36a83e48a2b233453a892f0eb50f9e39c83e68a270bdc0c244fd95be1b3c1f2811d08ad10e640d8a1515be29fc36a89f1138900e61c5818f0a52063c365826100d213f433b803883bb0cac21c8337029e14a40c081bf03b913c630e89ca878b0f1c5bf83c489b32b940cd865a88cf084c0c2441d80f6107212dc2b704b501be0378ae7154e2344278876315bd107603a842287ab2b9c3b183d48737149415c841c80df0cac56f881d00de110453f831680df14fc03741f7856e09f2061c45707ca02fc06141dd80d21362042c2570f4d01be56f87c7103a12fc5078a7f0daa270c4e2806f03ba12cc05f825f010a23340fb86af14a20e6c21582e706f1021640e84bf141e2b7c36a8a7f138627143e3806f03ba12cc05f825f010a2b5c3a78ad915be1f1c35789f108e902165728a7f103a26841cd8379043602142f642e78bd217b20fbc0bf15be29fc07785ed06f102162f4842a80df01bc56f87c7119a20745078adf0daa29fc4e2808512c62b7c53f8a0f0daa271435783610bc6070a042c963103a26840e1839b099d01be56b881d010a01bc36140858da22b7c53f8a0f103a1b544e2808503160e34070855d081a070a042c81d097e283c56f86d514fe270c4e28ae5037e174c4d0839b05ce07dc28a852106f204fc23380850a251b4656b8a0f15be1b5453f89c3138a1f1c35783610af2178c4f8858b0a9e070456c85670e5a0e3c20689f302ad07063a98629061d06fe0e081be8d530adc325466f8496181c3ee46698cd23c222b3c32b0acd070e0e1830e87370eac1cd83d08c9714840cd82728c6b148422d457d8a4218d22a4c7c70e0a10ba295cd4705261ef20eec49f03b9092e1ca87dd04961e2225dcad9028a19ba259c09701461b4430e89c2837f06fc0c044ad8c5215f2241c7630f8e11d2240c541154e2b9a09ecad9028a04f223ac42f16fe0f62239cd710ded102e07b89c487ff14f443243fd941a21144fe4109809e101c08443af95ae31a439443a990e6049a1cece3d09990e4e73a883686f7206c43e43779c360e443d04365880e1df21a3c44106790bfe1fe841b07e10b263dc845084ab09541ff42a584be1d24133428b864e12ea142ce0f0f8909061448156844b2a5c3e583d8834b0694112422d955a18b43d742298d5e1d8c2284083861629cc3c040078106001c25b8ae4808b011413140078106120456b800715c9079e53f8726818f354c114400795b6120c041839d15c22b74333800712620df4063866712620df425a84b3095a2b8440d837b109211cc28d81e707021a3410880f315be1544348822d103613a404980970b4e15242ed8595054a2924436840b050908b656c80dd0751079e3938ade818f031c1c086bd0efa1aa40728ad90fce1e52063c72715bd001e04184b5073a2b6c2418ae106f6001c201838103ce0e0420184b3095a12d4570837b109211cc28d868d01e6031c56c80dd0751079e3be878515b1001e241808306f60e7425a828b1d2e39b424282ff15b61be472b8ae1073e33c43208d031a1a2b7456f85e318d208bc1b88789075e2b6463f814d01ba079c6be88150f7a001c03685a5008609840c7852b0305001e69e8adf15ba001c1638f3c800f386c1bd879f072233c432080df1a96340c686822f06e21e246a38d6107261f842d68e271c7a1e2c73c8e8f001612bc11f84cb059a1344345835d15ba2b6c45e88b7117e186c332864b06ee11dc7088e230fae398473a8e8b0cd60b2427084751aa6001c23d847f048e3bbc7818f1105aa08b412082bb06ce3c341a383648f3f)) (q (ReplayFast.packedGroup 6 0x35f43de8d3d15be015446f8cf115b608bc34d88150a56351c1b7826b05ca0dc46818143145e2b7c6b48d670f3a148416e808b15ad050e67883ae81b3072440a87f7045d01f6117837080ab015434d822e80ab01f456d86b7102a2b5c0a680550d5e33c456d80d90ffd015606e8adf00fa08bc6be87bd1a7a351c46d881515ae237c6788adb0e52107c11b852100aa06dc03584c5056e0cb427d81430a6a14ec17c814908b51ca6681837105ca0dbc29546b795ba01ac262819b056e20da31ac3810fc901f603e822e86bf066c464407d99e22b6c34d88150fee01f4681837105ca2b7c1b7852a865b16a42b883ea85eb21143044203908a15ba03ecd7d0f7a1a6c69e8d4711b62b7c15b819b046a08dc290881515b6083417287f711ce237c6788ad718d21ca429582751ad21e643ce808b05ba131403585a9083e080c31a835f00fa081216ec6e715ae0b742d3856310921e0a16ecadf0f3208d427d8261131e0bd441181a90cca1ecc03d82dd1092164a17ac98f0b4e0a1a045cadf0f321cc43738829065a13ec17c82f50f6609641028185131e169c024805f0f26022a196c563065a212435b48e7845e1a6c40a8a2f0fed239601384fa91bf237c0e488150fee08ba297cadd033614ba331c53d0996389c166866291bf2b9421a8441108a237a295cd531a7a35f429541e989da0e0a01bc1e9006d0a4e68687dc84d7354c135829291c331a41c248df941a28bc4fe48dd9afa1f8246dc26d1aa60a4e6b382928fff31a43ff48d9888227e421a8ae491af11041f6848d145e27f240ac8151afa1ef23f2c5a90fc91cf604f84248447088c39e8ada82bf0a840af84968df70d8c37d8386852b263c14a8084919f2b843f382da8ff728bc3fd48c39abe35d23fac9d313b22bca3cdce1b07221fd2344ca2f0d11170637485c0878f02f43db43bf941a272c36a8ade80b728343cd403b877e0f1c05c80728057066c015857d0c9600ec02d427d833601b4461827d0fb523264648adc91972a9c57348c9898a0712463caa70ec923165738521058121364268ae6902f205c0c348c380da16ac39281c4918327345c389c884e709cc13d803b04090f361e68ad887a70f4c57347498e923a0a45ac73100090e5e39883970cc90f7e5328a8307bd1a263448adc88bb06b415b845d15b122be42f81269157287c4e1461d95be1f1c30e46059cda0e7c73a8e8f1d161196345866b08bf0d742e641498292117c232860490f71b9443d45f3856e066c2f9436f9a32345c6b38d690f321e741b740c581a20efc0628186914b1b541f148a38326105a371ce230fae1b8c71848a19aa6356a44cc7990f65122e78084e109150f6e2ce81ed078905a64548169116103d6573841701ea0f6a44bc6ed0e0d215601080a68da3215436847b38cca000c39881848e3f2b8435787b3065d17062e0871f04392246210860491171abc3b1821091130c3c28243d393420f4a0c8c3b5000606aa02dc05b03220612443ca2f110d0f4e53783d2910f0c3c379487f8806029a0eec32103b921d61998562881703ec205402d8412017c0a38049005a022a42dc7ad0f620f2a2c9c8bd0b25215e1c0853f0f291e9e36a8a0f02a909de05c827689bb398473d84d70cea137c3d384dc8dc71f5c37188c11c5d1f4e73087ae8f47216c746474d8a7e0cac30a472790ae1d4231dcae710ea0c4a2e5c011001e01b42d3874d0b9518561c085808b8b0adc0358202814f2b5c12c80a70309162656e84b70c29149e0dc85d283ff08bc0ff43858b120e1456d40f58a4e2b9204bc09d012e053443b8ad881ab03d406a83c4841f083c68b80df0c8233c46778b3b1a31055e203815684cb099457140f181e22b8a0dfc63b0b8903a60df80e88dff18ec37f44fd89fa2b6a259c4b315b51a3653f87a28c732b9c1c0853f08a116864c385a083ef07dc56e44bb89762b62241c48315c1070e46681c28213042456b4347886a0d1a209c4130d19041e0838ad6829f053c5734337866e2b9a2eec5dd15c5162e3938ae2844b089457041e783ce2b8a2aac8d30aa9036606c8ae087bb10fc11a863885832b9c160845087a72b9c1ee8b9f07a50ef61de8ae087130e243e945158a2a2b8a1e2c3c515b115c6196857088eb12042c5432f88ea2b82033c32f00cd0a2e21e828a864b234c19241ab83563a023adc75b0c25092e125869a90fb14fc190885090cb007400c821c8047008c00f821c9097119c1bc40d381a2034c3d487b10895076602781d880e706b4139407180e201cc226483b941a0d121bbc47706ed00be157802e8d8f1b1c570405780e600a402b41d983b22b6a41cc2491d163a341cf8e5908fd1d4e56f87050f2a0f5a2a4c54915c11cbe2a48ae08be3067c1da41ff8be21d4a02dc1ff0056016a20ccae508322cd4204405389da1afa020c7e9001100d6020803504e900f6029803d04e916864c8898f06061cba0d5ce83079206aa188cad90b4218a418842a7854e0a32248c14509211e0e51787828d6f09bc2db42e185c21ada116c8cd04590bde17b8ae4805707fc01581c4877b0ef45c483a6906f2cdc0fc47ef8b2a02942ac47e588061caa309c6130d351f4e04f86b88f8b120457047b995ca13cc17bc2f70d851ebe73d84d70cea137c25281a50576128c3d3cf111e021984345879f90263a4230ec61d15bd) (q (ReplayFast.packedGroup 6 0x11ea135c5ad04d515662d68e288a7b14f413545279ae61bda28fcd730f79083e1078d4a894f083c6a6400b841e002a06fc0df1a9511c606f8d4c88df037c0054385870a11ba1cac38508e10cb61c28d48845f08bc1ca427d845e129a0d8c1b1072903c613e8adc81a7100c078402b80562b72067c0cf01a5049e00a812683d70cb4573403783d600da249cae500b2228a248c3230b9506fe3ba8ae0818f06fc063422384462b8a240c5f315b90fb62488ad685b729ec32f420b8a3e2b82051c095014504c62ac85270496120c11786130d36159410587610ebe1c1430885650b4e2b9c5568a2f05b604c43bc42db8e660c8435f829515c5082e11786130d3615943e387e715ce0b6c1058625145e15d451788450b4e1f9c203848113e20c8424986bf07da173c2c986230dd62b8c1c7882310d20a5436d842c8ab331fc0d884a70eb61554634452781ba31f40d88ad901ca092c240848315ce1564309869b0fce1f1c2b288cf0eea1abc5728523118a149a2acc0dd18fa06c425380df1afa1562293c72715c51286068887a849731a411784a701be35f4348824b0d1a08bc2418ae70d92184c34d87e709421d843af82830d36127c29f8321142a1c2457288d90a4d1b266be822f094e037c2ac424b99de092c2ac46919afa08bc25380df0aaa1d6c2ac468d845e129c06f8d031a1a1d6c6be85588c2f210c30b4045864214fc02245598ab21a3231ecadb0f8e22922bcc1c91a0a083c31e40d79a0a083c0e485591afa1bd431e87e0807b00f406b44838d2208bc25380df1afa31a42418aa715c1120e24185550af21d6c346469199e2190406f8d7d045e1a6c2ac86f50c7a1f82260c4af09811a3637a863d0fc11a263f086f48983130437a466f945e0cf231ecd4d0c6518ee3448adc8ba306c425345c1954e26841a5458f886a149a1cbc79910ca1ba41cb4579801612bc69e8d4a8ab3002c6a684ae8aab2b6463f814d044d1546157832e8a87386c71182d08a6b100c18f804f04a1147e3e38796887710ec56d410b95ae1054085413795b2107c09b449393222544242c40706420fba23ec32104c504de56c806b026d112e24386988283017c0a041d9855e11b437e81d887b31b242e843a195ba08641d043d195ba13140cd8749056e01ac41b43a195ba0adc2c7422394fe1e3a105c62d119d080e29a8ae683bf0f645c083c283b711dc31e86e7116905ce72c84870f45049e56b85290cdd045e421860881db3c2478589dd0cb2345c68c88650b82036c56d874b041a2b72066c8bd107901be190847d092627c44f189f515be29fc03780ed15ae01bc23e8493090a27c44f189f5019903b62ac8ad703b6203a066c8b902e62b7c53f881b15c22a843e080ed0bd21dec066826e81db1d4456f8a7f15422e243d487cf0da61b340ed826f0aaa060c30783b1024e2b64036852f15c903363fa89ce80df2b7c53f881b065611f4249848d13d627d42a1851f15ce03b41d086af15c21eb43d8820308da1b4c36a8adb03be045c3a888bd04de2b5c382825f04162b7406683b10b4a037443684550aa20cd4111838f07a201bc43543a181da2b7c53f844b06c22b6c08b8ae102332a8454c827081db2b7c53f89f10bd20e845708aa1153203b4138826f0686046434640ed8a8627d44f589e30a3e0e8456f8a7f103627c408b857901da2b6a1d0cadf0ee2080e4f887e4822f2b7c31d8adf022e17a42f189f513c6150c28f8ae713e227ac2bc868d0405045e4fa89e310362b5c2a1851f15c22b7c53f89f113d603ac08b8adf14fe11b4407411784162b7431d811706422b9c195848d0a361fbc12b855704be10ac1d082c08c7727d419089e3065627ac3a887ef0c75147e5538ae08417082c5538ae0841727c43f2849315be0cac190847d13c627ac4fa86d30daa077c10586910bd209bc3a887ef0a3d1a46190854313ea27ac4f18ae1155a0cac3488adf15322a8424683330a8609c408986af02ea213457246918ab21a4405685948d232b84246832b06422b7c36686d315ce29fc40d87510fde097c042825708562b641c0870d01ba108443587808af32b7c2f485e315ce29fc2bc82038642206c442855906560ccc3a885950fde02b40c18203031e098434847e595be29fc40741df83be2b5a3e7cadf08920f5c3e582708f6723b4573479393462b7c187878d8e0a187223cc7d70f1a122423c474995ba01ac262852e8e532b9417c86c28c771c1457045c99df239e426b8e910cea1a2c12686610cd615a474585bf07690bae17580030b911866537863a89cb146c35443c19dce3bb427284810c310eee1e083bb040d1256190853f09291bae431886f115907660ec8ada8d6f2b6c50f858507c5028e05186ea8c8716ac25b87da87ab2b9c46883d487a30e3c46883d08be32b942d58a2f15ba0adc354819b025614ee41b81c48a6b10d4462448b8cc2122a183c521060d132620383190e590a4e4d0834480632b7468180310525130631987e08247048c081844688b71f3c56e4371881a1572196c4fb042107fe0ff847082db1c140b641ab8be206aa03ccadd15ca0de413c807900550b963a48e8085bb100c32d426b898213242448e26828716a430a40d98c862b6202ac05518fa06c434d881515ae2b64678852b0dce1cc400288e080ab0154572408b883e0374196405581b2) (ReplayFast.packedGroup 6 0x11dc1cb8242880338441b943db889605ca1e3cae508462d7420443bb8a7e196a1cac0390ae22b6a1b2c3950f9a17fc3ec42c98616186215cc81109d1036656c85a70942036214fc32106c90a6e78489db1e15097624f849484a70e740f084cc84630384300403181d600c4678422f9a061a3210ec8610b9607862448e2280c32b6420f806083b3121c7488699100507162d58a2f15ba0adc0cd805f015d06be44d88931109067e42485b2821b1abc0d683a681d708bc3ee87890d8201f2063c991053e2d641f74073863e0c8c4138849080e187c13085290316026c572852115c201fc3068adf018e066c075819f0882263c4d289a3061e190c35687b70b460b8c1bc825d077a118c01d81ad00e615f4019805d0af60432096cee71cf2135c33a8ef90259067e190807f0c1a20ea096ce750f3e1ebc3458f091e1616fc2e6860b0d9103ae5728ad9016e1aa2063c849064201fc3068add145e1f6a057c53b15b9027e69e80ae81332b643f385a7019d025632080df036218cc6a38d5b08e6386c56e8d05041a219c6be87cd062a11dc13586df1c220b34711854309a2172c730888280ff01fc413832304c2187c05b832115ca14845708099154e114422086a90cde2b7203fc09f06420c64191826115ca14844138ae101322a9c0638e57080e0c7c2948aad07e2264422884410d2a02546788adb1df2187c04d818b109201fc1068d7d1cda34f463e8ad9073e3b9c5568e97154e3cf456f81311c3603ac56c872715be168c0c186cd101d03ae096864101be06c431987e11a8e3c642fb8d530462356c26582cd09a219d43c385690cc21a2c7478e7910c21b7c075851e825b216c1e2812d15be024c04e80cf0bd20402096c12d0da6203a096c727101e09fc36683c682031e9414d40eb8cde1f346828866818f027c1918261080e0c7c294832115c2026455683f113222b942908827154e1144220869515be025456d804f0c3e026c0c5831910921cf41c4825301722b64393807f033603ac3938aad07e226442208adf003a0cf4407881b0b561b3444b81830f6e108c2d18873018d03ae0cf859d0b46060c38286cd01d6100407788f311f60404096419f95b20f140938163030a067c35d8819104622a445889e10a6104b615a8186818f20a445840af8a3e354c3e6409f86460984203831f0a520c845708099155a0fc44c88ae50a42209c55386950c3e0c644248ae30712027c03f819b015e01dc2d582c8815f34f404a8cf10c3e2b8c1c48c7d15b60c84570809915ca14841918261104e1a5418f8529155a35f47368ad9154e2b7c72c845108823a5c79e8a99154204c404d866f025a1674682821d0c82037c0d886330fc23b9c30f83211e320c6470d840718d2049c0578c95018e145c13586df1c22150c1668e230b5a041a096c09515b6212418c861f15c202641918261104e101c18f8529155a0fc44c88ae307122b6439e80b901360f14093869d02c61a8c0c2819f04fd041e7308e750b9102be0b1869d0d4a1a9c0c2819f030e0cf4506850b13ae152a03fcad915ba1f9c2d380cf0ba901de03f80770845028656e81c503f60ae41dd820481332b9429088270646098419080a115be2b9430f8827063e0c8c130818b06420c64424809915be2b843b1809515b62b9418f85290c3e209c2a880af035a1f9c56e864b0066041a057c321109202bc56f809515b62b843b18551064614d45718a7306420cbc1d385d9068a28840ec880e815f2b7451787da81332b641c48099016e2b8c05788d114e6197c56e8a2f0a1a0aac0d781e1011102862288441141a0d1204acae10642170456f832304c2101c18f852906422b8418c8ae50a42209c228844106962ab41f88991153221243748a2f15ba283c5128a2b06260c2c30f87a706161b544e587c715ca066c2d5818b025a2b940cd8521013602540498651084620a405087ad0f62097456c859d018a22c2050c343014205c435c842515b202e41ed412d82b61d7c12e8ad9025a168c0e98182825b056c3d887ad019e0f2c0c380b9025a0ca421246e988a2110419f46db861629bc18946c98cd6064474546078fba181c0d844b58f9a181c1ca4213840a0614109843a886f10dc17c85ee88332b9425a84188d3717dc4184587943e161a215cae314fe10aa32fc4fb0d510a96497874105490c1e11a830689072b6c50f848289cb02e42fc84e515b1194e2278adf06161b5432945258a4a2b6a31ec4710c650ca605783288b0701f43e644838b0a18f208bc987022d092e25b86ca81eb2b940cd837901e904c61258aad026106c60d887dd0f121b044334131826235f42418ae70e9e31f42e885f30d361b042418ae702621d3c63e86c909062b9c098874f15b21a6c681865f1afa31f42e8846f095e1bd43f08cef041a1f746a988c30b061cc4002822718d11b260d887dc8d37120c57381310e9e31f42e88d0d0d361b6c3ee8789041a1b2236dc48315ce04c43a78d7d18fa17442f946c999de219a34dcd7d09062b9c098874f18fa17442f9868d8ba234343c480310d1333c4433465f89062b9c098874f18fa174406f8d3c8c272b6c35a83170c2316141874131826235f413e85f2898312ac26045f388de11c425786330d11173e37d8ade844f174411345cb9c7e1e2a2d6ce3f0f55133671f84cc88f738f43d54215842a))))) (q (q (q (ReplayFast.packedGroup 6 0x1b7c70888610a86041a0afc8450d5e1f1c36a871f00f60d0c4f381190b6d04165538292819b3c2478586690c36276c280408b95ae073400d8ae308060e0472c8e971df22b940048c6904fa01b456c8c7f0aaa03743be882d05fe181c2a78e6d0842386c0458e070722066c15b851b1afa1a641008f1904aa0d1c79e87810a0e140c77380cd070e0e8c74085d90f0e024c0af40cd88422b940a4889109620de2045cad700362b8c0e68ad908060e043be88270011006e53f801b061a1b344d2880e803731a413e80091a7a037c6be8ae5033608d411b8b43073e073474b8ad700da2b6463f855501ba0adc04586071cda080434c8e1b098218cc46e81db1c0e28344228391068e14f438c80cd073a134400d852b1c1e388c3eb85ad1cf23a3c345835d020a12dc171824a820b2b5c06e8e971df22b9478c82551e7a074472b8381105a0bfc22784211dce141c082401b9ace0a44136801a83b708d441384e683a339b410e8e611cf212241c941cd95ca0024506884f03a218b40cd8aad0d5e04340e641d1909e283457280090d5e2b640cd82b7039b1a64556806d0c86280c05789a513461c8432b83a68397101c130807e82b731a403e8ad70f9a076a04dc52901350416330815f0ad103d621e843f00fd02b625b843504b902ae20f882c8013002457240958db6055203dc7c7143e1b540aa4075893206e425b81fb086208140e681d102090076137843280130074004881b14fe066c5068ad7101e0c5c2a3846d0d9a2b6c03d843500e901ee0cd85210436034c2878727061a184c56c825b056e0c6c34c84ed07f901d618683fd0b022b6200ec52108822684228838b071a39b435280090436079c72b8f3d134a268c1cf881b18d209f456b8ee7015a08344108d7d003a0e2c1c6882114fe066c290806d098a15c417b85bd04c219dc21382b70ee62b6404a85ec803b0c343098ad918fe155474b86a90fba02d469e85f300ea0adc1c5838d1042066c2908d5300da062405280ab0b320ec4130819503ee0b5c213801d1e32072c148822480eb1c144d2830d15b20adc0568441103629fc2908a0d00da0c3c3c985e30852201c12f859f0a5e0b5c003820500f601d417840958b2e0212004c52115c61a941c082c90452148457186a503362b5c004852115c61a9450680f5086a10f421f854b155a213c4fc4009801210d41fe8725113e1a6415b8ad918fa16742d182551afa09f41068d051a1a1f742f9852115c61a9478c8ee707020b2472c8d53141a3cf469e8e6d02b61c1440885e50c4e0c5c4e283b51d2e33c4245809482b734f479e8e1b072231a413e8d0d0fba17cc26582cd0c7a1f8478c8ee71aa6283456b815b19e201f423187cd0dbe076c4308e110a86398473a85c91d2e2ab41a2422995b61f1c36a83170d6e204438284f0844b33c404a4009908a148435283810592066c506806d04520b0455382b9058e17ac05781ad056e002456c8b6f0b3a168c14e86cd13f21bcc15184f9044a1ac426c8a25113e1f0433c82a70bd90a760c1829d0bb6105c0d0c5ed0a1503d629086a5070201b411482c101ea063c340871d09ba1ca422e854a81eb0e0429082c1154e08a4201806d05d20e0407985030a0e14841608aa7045215c426286a50592283442788e30bbe03d417b872904f220a41ba86570342038404d845d0d290ba62ae80e501ba2b641bf84f909b906860cd88210302200433b89d508c20ac417481a10f821f2c14b46a588822684160469d95b61f1c35b87928853178c46984288c272ab4259c657038502b640d8a7f141a2b6c3e380ad0966184c12f842b8bc610aa2c0c2b70d3113c656d87c70daa03bc27843bf86561602186c7270619056e3e386d50f4e056c1df41558d6205540ad425d837209720afcad701b6057c19d469980da16ac39280ae8d2b28340cd88c5154e17ac171824b0f0919de2fa867680ff01fc32d44f195b6283c36a87a709e11a36405809e88f311e473046639a1a181a1e9caa707a518663b18ae688c7354c23143978ba218f4293820d15b633bc19683968bb318f42f987e10cc5173635783c2893f127c23b43298c560ca22e5c71507c9149e3e885268b672b9c21a853f109909ce22182dc84032b6406e8140832b0604410819504e608022bdcad901ce04dc0c04255908a231a00ac017002a187c12a45518fae16b22a5c5290a9d10be072842e8a77283418789f88a6b0c7c27f45279aa6356c24f85268a63216455680f115c90da636f836888e7354c239451f9c1e0872186c5a3010902ee03f8262815b02ec056830c8a1b215c4e5815502b5118e3e8846289d31f4440544a19ab61f3425044dd8336131405744a19cb2027c707821d0dc6051210ec559043911ce69e855b05a50e5e6a98d5b08e6149c1cb849f9a7a1f32169c09f072e0c520a2ce5909b9050656c80b5028a0b4a00dc01d00362b6412c80dd0281125642287da891735a43b78ade891339b41cf8e751d1e3a2c420436990c20da42e544639ab6027a22fce7909a63a3c33a868b09150f6e23f845e8493121c1ed8e91049208f4245445f9d223a2c122824908bd112e73c837b9cc618120f1cae10c5a0dfa087cd7d15ba2b6c10681c90fa2228404f410b95ae078c087810b00a20dea0b1c16315ad02ce56d87c70165109620683ee8847003c27d81748813) (ReplayFast.packedGroup 6 0xb440d8a7f15ca12dc42580bf07c6014400e838111aa0e341c581e701d217b43b98422803b2b6c50f87c70daa02fc57284b704f220a453f884b1036222c07784fd018606042f6801c830302fc07784fd030d00b65728039030200b443a81b915c60b140cd84b708060adc06e8381086a14842d0884504ba148421a82c70042159a12ec8c503d6097428d82e1055e0fb400080a70c8e28bc35986d884bb0e040bb843510ea06e415b80dd118a1e0419b851b0a0618042f384cf155a16241d986310c5e221a12dc0ad0071060601c8adb0daa1f1c57182c508060e0421a83bf10ae03bc1a185a1108a287c0c0402d83720adc01641ed908e09fc13781ec849724c42f481e7044623541b842339cb239841198e750126172211dc39f1cae0b340ef84d31c0e383c3cd81d0846739e426b86751cb23be473081450f3e39d43c3868b07921faa114c5f50eba09ea112c07d097e33c410ec5650e5d081e73d84d70f3e1a2c15e8f3d1dce19841e08d3d0cd61f341bb8172840b01c44724181887602fc08e800104fd05b603582b715ca05b40bac19b106905b63dc8ae5016a066c29084c5036a08d433b40b7955a2b6c50785250e2e1c4c38087db1346269442f880502d902d657284f30e52060203ccaad15b218b42a48ada80ef0adc290819b037212dc32f84fb016a02dc33b81750c9901a65718e571cc21812015c35f005601a427d40338a42066c27d864b00f200ac279803300ed05ae68282330486359c6b4807f0f421e740b5420180c613740d683bc83eb1654458882907b100de57284c515b2107c17b8729033604dc1e88037104217120f6c57f1101078e0dc82b1040e16220f0c00b095e34f410740cd853607b406641df9c0e386c1c883fe83b72b640a68c7f097e12d20ebcf091e1616fc2358004839b22fc45e85b50eed01d654d807482ef1274209417583020c040bb817482ff2ab40f1415f93460bf20a0c23b096904be23d81e10b590086010801f00322b5c06e887e824b0c54086c26b008a0b3422f4107945e1f6a082c0451cf20f6a078c7c7155a1dfc32a83990695029670d83910ce1011670d86df0089028e7088e2305a1022e1c8867080ff35a40518d6680db2b8c12f8428808b0e444304001800200e6573876307a5006e708849e8013381c41f83730b59000600486af15ae006c56d87c70daa283c05f8001008a00e45718237046a01b438f8aad13e2152c221850c80db2b6c35a80a5141e1f1c36a83e50b9602fc56b8ad903ea18d41b58aad109e077c3bf87f3025e18bc22c817f11110116000801b15b61ad4052800915ae011411a871f155a283c44e88a713fa11043c987290a962b8a022c00100362b6c35a80a5141e1b543e380090d5e2b5c56c8237046a011431a841f01ba16a4571872d0e4629fc061837c808b213c078400180362b6c50787c70daa02fc00486af15ae08d403f80010e3e2dbc5568a99154227d44f589f10a36022c571838104e61432000c07f001208d411b8b4315ae006c56d86b500a2029450787c70daa0f942e580bf0d5e2b64422800115b20adc0368aad0a6210bc5728b39091e05040cd848107420b8c10940018a3603a406e838b0d7e000422180450efa1d4c57184fd058501fe004801b19de03ac13e84711a7a18cc46e8d7d098208d470d8adb0f8e1b5450785cb1a0a01f435a80a5017e2b5c78c81051e7a041c38f8aad1d2e0e4457284cb021a2b8c72c840307020b347738e6d08e61b7c43085c91cea39843eb8e231c1e381c41380f500fe1e5427f882902bd043636a8a7f0f26203a083c01b15b6283c0828f3d1e3200246348cef01d609f42388d3d0c6623746be84c11a8e386c3e386d50b96341403e86b5014a02fc3578ad715b231fc0a68845072239b41c284cb01ba0b4c36f839d01e23a5c0838adb141e1f1c36a80bf0d6a02940fa85af05e61abc39384fd0c3a060c20286f0820f2b8c72c83810ada218477388270b92381c14240f1955a1dfc317853a81172b6c36a8a7f09fa115c2c380ef04e20d2203ac96905b5014e238863311b9006e0e68e9715ca0834004827d08de2b5c036801b15c639641c0808b0b3a169c6828d0d0fba11c425781071c0e0e445a18235033635f469e82390c66237429e82cd00a6039406e85230a5231f43948e1b0e3221846a98075108a2a9c12a810d037203c203ac7811dce141c28182051c1e388c3eb81db096e146c17180750b1d014e00d8e59020e381c634827d08de083404585a71a0a34343ee8471095e00246be82391a7a18cc46e853d059a351c11a82370722167456b81cd15c6100c1c08e971df2153c1f880531c363c6412a87191e7a21847738d53040235f474b827d08de19f433d81250b9a39b41b1829103ad080663e81db0fae388c1008e0e840b35f4634827d1a1a1f7456b82018a56118c0fbc7310dce001431f41db84aa3cf478c8e591df231a456b8e61028a39ec3cf8f091e1616fc26b868b047a182c4ee800503b6199431f866b0f9a05cc23b84ac83af036c0d581d683b73c6412a8352820f09f4106808b0b4e341468687dd08e2167456b81cd00362b8c20183811cb23a5c572800900da04c40568f191a7a35f431988dd046a076c413807f01ea0374736872909fe1e5463e8e1b105228346a98ee7020a3cf41c884cb059a057c678805502b6)) (q (ReplayFast.packedGroup 6 0x35f4572819b0a422b8c1c0820d1e3215b403882551c3639640228ae51d2e2b8c77c8f3d005a3b9c69e8e071c1e12843cd8f091e16398423489dd1132081a016c38108060c8c07a81ea804f2b940cd8521056e0e243be80af00e2009c27d84f304aa0842012ce59008a08cc1c887d6800700741a58aa11532283c36a87c700722b8c1c0840315ca00a4422866f067a16ac000819b00062b940cd85210daa2b8c1c0840306161e541648523087a08dc2b684fb1042009401381fd0412073c0ea803f034e0284109841d0771000e35889c5103a204401685fd00f60d0c1db8003117a16340b8870b05de260c0fa88b10a4620a41c383c7009a1bb2016c7b10a221c12014c029005a00a453f8adb0daa203a016cadb0daa1a72014c02d15ca131400e8adb141e149401c8ae300ae1504290819b005202dc03c86af0ebe1d84349876d0882268c1bc82f70cae018c1de402995c6007401c80570a822b6c35a87c7005211d43b0834b0b0a0c3a014cae3003a00e402b8541005a2b6c50785250d6a1b543e380290ec20d2c2c2830e80532b940cd8381080613142848809035a1c4c56c81370976018403587490e5607e401487b90425018e0d685f50afa01740c280630d2d01e62a087c70eaa19544ab862f061e1db202bc01d00720e042018ae5005a2b6c50785210102015c03c8237046a1c7c0a18ad880f31a940cf853902fa19fc42e807880af00e41c0802d15b61f1c2a780e50f2e015a040c381154e2ab42a7805795ca038c291872903d500b656d80810daa00b453f8466805b007401c808115ca2d742918adb08820d2c5568e970c1a170479e8e1b19de19042378a0f0a4a1f1c36a80bf1e322b8c72c84030702211435e88d713fa34142d580f51a7a381c06f86b7072212bc075807d0c6612f426582cd0126381c72c8ae51dce10f477c823709f6237402b8d7d004e077c0fd84730432383c06d802c8127025418981d30e09020656d86b501021c9c049809b0b0a1c1204dcadb003a1bbc39386b50f8e0d84054813a81272b6c04080930d6a1c9c2c287048127020430680010126279c4f7859515b6283c53f87c70daa060440c81591385024e53f84f08103007401c8ae51df22b6c2e086b515c639641c0809306961bbc4d1808101361614382409b803a00e46be8adb0696268c3778d531a7a170479e8a0f0a4a1ad436a87c719de3c6440487550a1203c456c8c7f075e02a463487131d2e05340d88141072e11cc1eb86911a0a10241358045136638441668ee71e16150c3e940818f8e222c040409380720e0456d8a0f0a4a1f1c36a80bf0c1a00043ca888b09e203bc1a189e713de04740a8859481031484462865301521d6200ec01d0a7e00e203bc12907e501260b58248805b1e6c0a2401d803a2b9421a803880572b6436687b6803b012440d801d15b20c9403b81b915ca12dc506802d072a00e413c83790e520bdc41480810ec6268455385610d0a18dc01580930f69020601c84fb0436000440d832514fe23142d981e7031e108c38480910c9e18a42a285ec805b2b9425b8a0d009200740408039108a09e44148379103629fc28c802d0001024e31486ad09d61a12040c01d15b2263c03b8ae5096e2834024881b14fe2b9c1bc8845000207d40cb851904de1abc162821b03cd01260248038805b2b644c7802d04de17dc06a828c80932b9425b827910520de4571838100ee215c0dc8a0d058a100c00e8ad901022b9425b827910522b8c290837910ae01dc0dc8a0d058a066c00e8ad910920cac28d8333066223144c782b901d2030c15787c10f9600040168169117a22e414b81b3009218a401d809315ca2b8c28d89a11189024e35881a113b605843f680d08103174c24c81970ae21ca40f584fb134203cc28181cd055e0204211846d012626444c483f481272a9c2b88ae307022b9420186b1138a277c305881d1022024c57188eb0bf218941e7892705d60eda049c0930c520db427c8032812715c427d83810092060c049818f0ca2026c05a408195ca0e6c1c08177080602d41dd8529024e05fc1fb808103c50736553832e832f2b940dc8001096e09e441483790a4228340cd8241131e211451289eb13d228ac51781cd03ea1f043e588bd11722bcc0d089db032e2734358856710221b3435684f8816b15c405a4241931e0a1a0e6c9eb065d06ce56c898f15ca12dc13c882909ca23ac48f404988061784275818f0d620944024877681d32b644c783310666146c571838115ca12dc201846d0d9a0f7435684ed0a52062c0d981830172168c18883cb035a00ca061c00106860ae456c898f005a22f445b81550c5626a413b857d0d5a16ea03bc01d15b201dc56d881b064a29fc3e386d50d6e287c18789c480ef2b8c01c8ae5058a2b6c50f86d50f8e215c1a180ef087602fc08e881715ca12dc36a885706f219144554051903227744e1402d931e22c200ec039003a10d4572401d80ee0144016801d103629fc57284b703361484506827906f20b8c4148519000228340cd84b710360adc06e8845018603a41e8841f00d628bc40682890d96065c2a940e9850e22c44f481cd0e0d030e4c88987059e1c8c12040778662007443a8ae5096e066c29082e300ed014600e825b15c9007601c8adb143e00b440d86d514fe007422089c4803b2b6c36a87c7143e) (q (ReplayFast.packedGroup 6 0x6e001801d003500ce014802115b200e42b8816c804b10fc01b4021803a000c55680391cb23be45728029041a3c6470d898710b21fec682800b0a42066c6be80210c5a00947038075072231a413e8d0d0fba11c4257823909960b3401984411342268c79e821d1a7a33c4319807d0fc2043c0ef8e0f0f36398473d84d7007e1abc38287db1aa6168c26d8ee70b5628ac2f881f505c631f401d88b711321f5410a80cd049100fe0018aad004218b427c801d007200a40018859155a00cc2208ae50336261c01f8033003a34f40018aad0ff6341442c8025004218b401489a3043a33c403e820d1aa61f342778e591afa09f468687dd08e218cc3f081df0722386c703800b095e08e426582cd021e383c3cd8e611cf6135c03a88bb117a22dc3328477095a121c6be827d041a341468687dd08e2268431987e11e7a3c643ed8a2b05ca39b4082403f83ea1a6424a4033803a006c0014025800600843168039007e11044d189a5004a1c142d18032804b00e40018021007e2694220862d004a0fa40008032804b007401c802915ca000c556802115c600fc4d28441009e18b40cd80330092168c0d6802480932694220862d155a00e40198699092900fe00e801b0005009618784f5049e0882010cc7f0ba200a41068003003a2ab43fd8d051a1a1f742388ae300722b6415b80dd1afa2b940cd85211c36100c72c8ef918d2008425f86910fa21d5c3f080491c0e077c506853d059a354c2318e0f0f36398473d84d7068a110401f8d3d1dce0092024c01d00062ab402689a3134a195c00e803900522b8c0018aad15b2011c02689a507122b9427982b7033600cc34c8494807f2b94357827b0ffa16ac0e282e3082e0174053402593423cf4634814d1afa2ab43fd8f1901e200946788048806721644c38aad03ea21cc437895b115e085a012cf0b0fbe26cc4db81470b9d006e5568a0d0689000e01c8ae30702100c57280290036037407080e301ca2b6400184c500c60dfc0358821006606b41de40039aa6006c06e8c7d0ba2000c00e89a11a7a037c70d8ad91afa039479e89a31d2e396477c8029041a3c64634803f0036037463e85d108de000c220801d13422b8c5728d3d01be12bc56c898f1afa038c79e8e9700720e04014820d1e3218344f389ef00021e040f588a91dce141c28186b3104609e429a84b10986381c0b285930472089c33287dd0a56014c7368024807f0dfc6828d0d0fba13043198d470fc23b9c01f821d15b100fe678886702b61a34708804504d61b7c2a182531cc239ec3cf87af09ae11947848f0b0b7e05cc4ee865910ee2264052401b8006110401c8ae30702100c00d86c306ae0d3c1f9401b80e2007400189a11e7a26944d18e971cb200a41068f191c36354c6be8d3d00ae1ab41bf8d0503c2083c01f8e070722087411c84cb19e2072416686331a8e1f840ef8079007e35f40018d3d00ae01c44d289a30d5a0dfc682820f043a072431987e103c2381c11c8d53000600744d08ae31a7a00a44d289a30d5a3cf474b820d1e320084736801a80f331f4433868d1c1e1e6c7308e7b0f3e135c2328173095a056a01fc0031a7a00a402b8071134a268c356837f1a0a083c6be820d007e00a40988003003a268469e805700e226944d186ad1d2e39b41bf8d05041e35f46a98f3d15c6083478c802104fa34343ee86330fc2006a01fcc7d0ba234343ee86330fc23964014820d000600744d08d3d134a268c356837f1a0a174468687dd1a8e35f410e8cf110ce1a340988e1b0722132c1668f3d1d2e3c646348e6d007d006e1bf8d0504fa34343ee8d471dce35f470d8e591df20e4426582cd043a33c403e801a80af007469e80291afa354c0388e59041a31fc2e880df00f201c40988e6d000600744d08d3d18fe174406f80291afa354c70d8f3d1d2e39641068f19108a0e4408384cb1a0a0b3468687dd0c661f8402b4079908a041c6828d0d0fba18cc3f081df18d2000c220801d13422b9469e8029041a31fc2e88845020e341468687dd1a8e396425580df095e00e46be8e070472386c1c884cb059a2b640a6819b0a423cf45d08e971e3212fc0ed868d1c1e1e6c7308e7b0f3e135c2328173095a05ac23b8cf10502131c0e282e3051d015e63f85d11a1a1f746a38ee715b2386c72c8ae31df231a401084bf00371a3402b8e230036359c6b4807f0e621e740c88787021900561c0856d002a00b2038c01d0006268479e84411d2e00e4571838108062b9478c860d00c6279c4f7856d07e226446a9821100021e544458d7d1a7a209c45485951dce12ac7038823117a046433284b904fa08e406f88c30fc201c402a87c7068101c6736802480d72b9421e87288007000c031801d141a0d12031c03915c6183404040579cb201140968e6107221f5a026ca0d068900fe7738e59008a386c77c812d1cc2028c28b8c95192617fc04b86a302c61e1c0d5810c8007007401c80030a82283442289f8804b396429e82cd1c36383c71180248007000c678864108de386c74b801d00722b8c1c084031cb22b94014820d1e320e4442283fd0b5628bc68281c908e212bc0008521033635f40138ad918fa263c43387d10eae1f8411f84cb059a354c2318045007e148c17181f51a7a22dc3e6889908ee38442a182551e7a3b9c7368232807f354c00e80390052) (ReplayFast.packedGroup 6 0x240018017002a00743938325004200e2004ce07141a08b4422839104aa27e42638e97020e14ec79e84411a0a18a42d1856505c607d41128cf101ae07242bc88b70a4e118c26587d50e32383c1218e6d073a1e6c256800909a2112a010c98f141a21144fc853b088226942d1860f10e607d200dc003003a00541928ae5033600e42908029002e037415b8a0d108a1f6c4fc84c7020e14ec2f881c5088202bc1bc82e30c521abc0958121105609d402c86dd0215005669e8003073e00541c88e1b002e31a400e80290d22132c7038d7d04fa08342aa87dd08e221140838d05097e1f443ab87e10e320e742318e0f0f3604bc2698d5303b600744228a0d15b200e40148d7d15ca066c29080030e4e3c6432187db04aa27e40e28f3d088226941718613051e3a5c73684771cf212b41bd401580522b6415b80dd002e00e4572819b0a42101c0278021002a007401c8b5900522b640018727141a21140838345134a184c0238ae502ea13cc20382b701ba066c29086430fb602bc1718567038a06140da849300e601da00acd3d003a005c506801513420d1200ac01d00722b647368003073e0e4470d801718d200a434884cb1afa09f410685550fba11c431987e1108a041c68284bf08c61b7c1ce84d11aa6076c0238ae502ea13cc00d8a0d008e03745728727002a0d144d284b28037395c4308e79003a2114506803901ba00a46be8ae50336148400187271e32190c3ed89f905c607144d2828f0c2611dc00d4021806a012c01e401b81463cf45728e97005a01a200bce1b04fa11bc0018a7f15ca00a400e80391e3218345538aad0002354c290819b1afa005c192898f0036381c506881b108a0e440108a2f0fce155c3bc8623068e15d44148823117e18a42b281a90cca33c425c80eb047211c431984cb0fc21c641ce802b1c361c6441186651afa354c74b839f0b6a34f406d8d471ab60c54707879b025e009a015c5190189008600d8391003a21145068e07002e263c0018325007200a46be8ae5033614846a98aad1d2e18340008aa71c3609f41cf820d1e3234140f08d0d04721f7426584710c661f8438c839d004231f4017852303ea046445e802b007e0a1c2ba88290aca06a4678807d08c6383c3cd812f09a6206c5728f3d14fe34f40ad84ad1cc639ec0ec8e570702222c4e182e7089100be634860d003a2a9c5568001002e006c0108c7d0722386c7038039005235f468281e10472132c13e820d1a1a1f7423886330fc21c641ce88450006206c506898f064a2b940cd85211aa63a5c79e839f14fe3c6469e8d471ab600dc707879b025e134c015846703ea046445e803f050e15d44148565035233c40ad84ad1cc639ec0ec8e5708060e043c0888b13860eb41a1802f0eed00fe4f386d68057206c506898f064a1c9c53f86cd0da6021430781ed0afe02742f485f7019e216c08083c480430e4470d8e07007200a46be8d0503c208e4265827d041a34343ee84710c661f8438c839d1aa63a5c01082b701ba2b940cd85ab0be200ac57285210b5617c410280ae805702bc11a8563026a0faa010cd3d0052083413e8d0d0fba351c6ad8e071c361c6400e8845131e000c6be839f1e320a1c2c985951046199445f83150b6a383c06d879b025e009a00dc017003618340008003003a00e45728325145e263c42283470aea07d431483a88037341400d8017131e000c192860d00021c9c53f8ae50072283440d88450042148c0fa88730c1e00ac4d289c48043000c00e8039005235f413e820d1a1a1f7423886330fc2006c00b8ae51aa618345568aa7005a395c7368e1b02620e4426582cd073e1344634827d1a1a1f7463e8325155a3a5c5538f3d1e3234f46a38d5b006e011473c8e8f0d160d74126866b1d1639d473080a302b633c436a8565004100de18a81f7013d00b635e831f0059006e2038017131e000c1928ae5033600e4290860d00022ab43938a7f005203740ba82b7008e13cc05d818f036a08d41ee83070c1e0c14324821b08da02e408d81f502720c241c380c10651005e00e80291afa354c5568e970c1a00045538e1b18d209f4001839f041a3c6456c85550fba11c431985f30fc2005c7038845072214f438c839d003628bc2ab8595023222fc69e8d690b6a351c06d8d5b062a383c3cd812f004d006e00b839118d209f400e8039005235f410685550fba17cc23886330fc2381c29e8e1b0e320e7456c8aad1d2e2a9c79e860d00060e7c78c8d05097e118c707879b025e134c00d84030475009e79e8ef91cda39e477387ba8037037474b8f3d073e2b9478c81d11cae0e044168027084216ac258834710d61e0200bc01d007200a46be8c6904fa08342aa87dd08e218cc3f085f315b20adc572817501ba066c2908d53155a3a5c5538f3d0c1a0004001839f1df23c640238e6d1a7a00546a38e571ab602ec00b82350bea3b9c01b801b00fe16fc092403784fa08342aa87dd08e218cc3f085f315b20adc68284bf08c604347848f0b0fbe196402f8194806710f421f81ca80430c3c36b401b945e29fc40d88450f06165449885e910de0cd2001c003006618b45728021098a00a400e8aad00721fec00d8441007e1abc290819b04020bdc1bc8037077900fe00e801b0882000c55687fb006618b45728021005200e4361835909f2137201bc1ad0451)))) (q (q (ReplayFast.packedGroup 6 0x1cc01d8087006e02dc03480ed03ae02bc2dc400195ae0004570402d8e8e00e2013c747008e00e2012c823005d006e29f86bd0a36080a00bcae100022b7400b8aad0101005e570800115ba005c0128ad8802f2b845568ae1002e2b8c0008add119a258c21c86170c62221a00bcae1155a2b840008ae5002e0b1456e83a7093618bc4434019942a007a00bcae5002e10d42908ae100022b743f487e30fce06b4195853f083e037402b8615027a2b8c04b8963119a01d428a881b14fe1bb43818265125a00b450b80c51182071c035401795c22ab40008add145e016c4d289a30cae070c5718ae510860e0469e80eb004e396416385571cda0e4468181e11afa1f9c63f822f00e21f840258e1b086a148477c8d53029a14fc06e822b08060b1431c87811dce006441580cb0a3631a4281869f19e2015404280170fbe0a440d5801b014e02543e4807b00f215cc73a803f08fe08f43a3804909be00e601c85b9017103ae03a88430fd21f8c56d80b30906287c3e386d50a4a1c4438781170da21654382829914ee03ba058cad915ba166c05883cc817302e407540f18dc239b473a40e99e123c2c32c80e881d700dc043c0870f8a0692074c0dd1e123c2c235825902120ab4150833a813b2b9c20883890efa0274413843f1189039e56c8add145e27bc4d289a30d5a01da06fc1f310fa20ca065cae10f8e141432986550766032c187407795ba2b643f3807681b3211456e8a2f01fe1e0a06bc9a303a5035656e8a2f06b60d5c2af845a81a3162c17a40cf9322261c24240cd95c617a44988334818b1464216409795ca16f420c81930a25023e3c681828047110419f401f95b6163439c856b018a2b6a00bcd0315ba007c0474005814a005c01185910009007e681886703fe025c00f40c58b1a0f9a057c517015d030e6818add0e6a31a406184be814f386c36f80a68017083c00540bb894e002a04fc0bb094d0246274809e807f39b4048803f1cea20e2017cad9131e00ba053c391014d030670d87c90181030e1768adc80f7386c03d40bf945e1b9205ec25f0e8a00b2057c66d080211e473a403d8e32170c2a8803d015e19d472c84df073e02fa057c7c3015e00fc05e40c18722154205ccf0d017102be73680ae817b19d426f80bc817f15cc05ec03b0d16021c3a380b7006d00ae006802a817708bc2e8866280d33c4c03440b99e260d9a01ccf11007102de7888068816b38442ac403b9e3200ea01ec39d007902be266803c814f0e742684017802e1d5a052c7d10ead02463eb8e62803f0d9404840198032007a051c4b503fd012e11f804a81431304025409d8c3e214204dc8cd0e45013e77c8eef1dfa3c4c0f2804e812b345c68c821f0639024e1ef8ae681232b74682820d0b05023e23b836f048500fe409803e811b0444296408b865617ea042c41b07f20fda040c845020d01ee0518e6080f3386c045407795ba1dac56c40739df2138a018c27d006101c6253863280d727a40d140699e32128a030ca7f10360182031c9a30951013e1b3804e80c32b6c18b86110c05013e01c804e80bf24b415a405d95ce2a0c1ea4059945e0bd202bcad901ba018200fc01f10a9013e01b8086809b0a8424b404b9c360e4426540499d160912023c66109c100fe73d8e90807b39e426a400b801612ba01dcf3d094900e679e82d4806f3cf415d403585060b2c339403384962b8a017c0d915b900b649582a48057004c118402988522b8a013c53302ed00960bf8ae0804310dc572401d8c1a1a8200dc3690089005e075832c802b2a643e58a1107c10026517871a8007207c3954001800600a400e803900120004506881b002a0c941168021002e15045ac80250fb6009c20681ae802f00e40018009005200541928021002e2a9c012801a804f283457280390a7627e404786290882009c1f983bd0d8606b41a684dd011a1b1200bc039000600240148015064a008400d802900722b94004857100d613ec0018015064a131407085230a5220843618379118a086c0c783dd1052079c23680168043214c384830f0d9a1b5a00dc001000600e40148009002a08b42a7824b0ae201ac27d881b141a2b942628a7f0042103429b801b08820de410d851902ad008600180390052002400a822d064a01ac2b88ae50a9e092c2ae88d5071a09842798821031e19741ee86c308da20a400b401b8a8e175a00ac06b0ae22b9456c801b0af500060048029000600e4027831900020084012822d002900960148571007201ac27d8ae50336148407080e50a4614a43dc882106fe08040c68185077a06b42fa4015803a00e4004802516b20c6420383f30052013c0008021002a009e57280390882268c4d286c30d5a1b141aa83bd035a1372012c003007200a4027831900420c942b88ae5080e0fbc2ae82630066264446a818f036a19741ee86c308da20a434d8016804301ac5728ad900362b64073857b036e1a1a00dc0dd004900565068344800300243068aa7155a000400a401794fe283440d87090122014428c86290ed1005600184c915b20c9401c80290ae229fc5728727131e14840cd806b0066072c0f584fb0d8616f40c781b507ba235441486ad0c1e1a6c01d80bd0bda206c3b9400998d2000c1cf8ae50052083400e80391e32386c39380170a42066c6be8015064a263c00d8c7d1aa6) (q (ReplayFast.packedGroup 6 0x24402285730d160af42e187c300ae1fe4271804f048e11fc25684771aa61f32018cae100022b743f1873f03e100ae0008d0315ae030c3444025801a006c023800b15ae053414f80051cae39b4571839f0722386c6be80011a062b840538c7f045e02ec703823909961b3c2e88add0b2201fc56b8ef900a634f40ef8c690ae612fc3458091057a170c3e180570ff2138c027824708fe12b40128476804f099c01440259aa6028a006c00515c6000456e801b108a155c12f8a2f15ae011c06e800d012e29fc1be81e700da1e0c17a85a5018e01bc443400d95ca006c0028ae300022b74422855704be28bc56b8047001a146c024877d0ade10542f482228037001457186830036008e0028ae30e86162c1378ae100022b7451788450aae0224036868e80370014571874315c218640008add00360f5402e8027145e211400a80850d8e0a6404480670052243448888b28037232c570400580022b74570800500d1002e01d8e96800b000456e801b000a1f14040400580362b840008add0cde02040128023003600140008add145e2b845728347008e0e040358507010e29fc7738ad71afa037441682ff012a39b44c884211c0e002a012cad9131e039a00dc00115ba28bc0008add008e2b5c572801b01ba2b642d38ae10fce00ac29f838100f201d40f48991004a0a1a015c04715ae039400d8ae480472b6c011809915b600e456b804700620e04007803706021234015403787022b5c2018adb00621b54570800115ba1f1c01180390c4202cc03587950b42016401b806480732b8456d87c7002601843b0861c80472b8456d87c700022b740598ad701ca008c0238403070200c41f8899100b200e4011804715ae039400d8ae48073004c14185e90f620d8201ac00115ba28bc2ba403180022b7429f803480472b84000806915b900763628ad88027004c0028adb011e2b82009c01d000a2b6c56f86d515c21f1c00980b3141e1494241801f00622ab457183810f8a2b5c011806b0f2a00dc38281bf119e0554077870f15b227bc0558782806f1b5406b402380261104337401d95c200c4571838115ae100c3e28013000a03943d4801d15b628bc19f89a513462b940118adf0d6a120c36a80a90ea500c6040801395ba000456f4005800a2b740008ade800b3be469e800515ae2b7c05b801315c2039435780dd15b21f9c1e180010f820dfc54c8aa11d023a0c172893b144e00ba002ce6d006201cc05b8ae315c2004c0728adf0d5e2b5c06e8ad90fce13dc02a8d7d19e231a463e80011a06027c03e80050fc208bc05d823f04d6038c07080471d2e02d41c08e59006e381c5718ae509e6052c04640378a3e00da018cae10026039456f8ad701ba2b640008845145e263c03b4013816e01cc56f8047000202d45718ae11dce28346be838115ae100c35e855d07e221244c882b3145e19bc572834701ce0bfc2108e6d168600e41858507012a381c005ce1b0722002c11c84cb0026011c56b86bd1092155c50682b3000219bc0738ef915ca3a5c01886330fc200f451786af00aa14ac3e386d500fe03bc17a403d807a3c2419d80db0292013205bc073016a2b8c5728a2f068e021a05ac7c5010101ce03988cb15c101ce4228072806f00dc56b40af81a62b5a056c88b15c1029e05f8adc802b25dc00a40a192c61092002c1b10009008e21a80228137026c15f8ae6800f001c56b403f866600fa04ec74d15ad02661058ae6812f0e3c3d9400b9a7a2b7c0008d030015004e69e8adf0002340c10740078026001a016c013005900de0098036812b004c04e401b8026006a027c013009d00f6009803c811f1704573408d802607aa043c013118901060208ae6810b209457340798026053a03ac013066d01ce3b28ae680d7004c3c04069858e2b9a033c57715cd016e1558ae68073004c2274027950a2b9a006c01304d1001e0038add00022b7a003cae70a7e2b8403480670616016c572806b15b600e4056800d04062b8c03a829f071e0e2c4228a2f0aae0774003881d00e62b9c29f8ae100d62b6c01c840700d2019c185805b15ca0c841018075053e0e3c57180dd07de1084517884507f605341cf8e57015a340c74b8cf11df239b46be85a718fe08bc04f8adf1a7a162c31980a10c1231a43f086cf0b22145c37f80b5018201ec773857301e2015c0748675004d01ce0f786eb10e20b6412f808d00f101ae5728ae70a7e01a402d806706162b840358039015a00341018ae300ea037414f838f07161be44228a2f142a155c0ee807315c200e429f85a5092211f40c78adf0e4e023a039cae315ca0c2c45481ef0dd6208c43482d90b62171c03c825e80d72b94573853f00d2016c033830b15c201cc56f80b3108a28bc304806b10fa0e0404c80de80d728bc571821b00d501e6572830b03de048c223886901fa270a03acae315ce02b4570853f15b21f9c2d3821b06720362039cae7008e2b7a035c0b301a101a6573843515c9019e09f8ae70a422b9202dc98f0606033a02bce6d073e1efa024c991130e0e0a008c00115bd003e007801106660b72023c01715ad010e03382608027010c56e82c715c1003656b800d0026038423e404380022b7a01dcae1007300ec5738039058e2b7201fc1bd01c6010a01dcad7002e2b7a01cc00115bd00de3678ee70ae608f43458ae50e8e) (ReplayFast.packedGroup 5 0x456f401d95ba2b9421a800f15c614fc56b8adf000a011c195808b1442199c40d8025031e08d41ee865d043611b428c80af0dae018c00189f10039009629f8ae5086a2b7c002808b14422b8456e800f15c6199c0158adf15ca10d429f8005008e0094014402b95b6007c05987c700da0182014c02315b9009e21a853f1442285404586f915b5009656b80430381008e56f8a2f15b22b84011862d0c4a18a40728521006a2b843f380010b4e0bec0ce86e5131e00140068ae3065617bc41483570e461a6c13788450e35005e4228a2f15b21f9c000801680472b8456c87e715be00045178845002f00bc411882e801b2b8456b8381001e006c56f8001000a2b745178ae5068e005c07280dd15b20dfc3e2800d00d5005e0078adf00022b74570800500360e0456b84030aba1f14040400f801e2b5c00b8ade801f003c04e800515bd003e1c0853f15ae003c56c8adf000a153c19580e107060c045708001000a2b9429080d48037006c55686310c5e0c3c506834480372ab40e180128013004c192870900022b7439380a7006a09bc35687670a9a0022006c01315ae0eac043854f0516038c27d400b8ebe102c378400795c20dfc31486250026057c53f830f02ba1b12002c005000e14fc570800100d22b72003c001000a1f140408adc800b000456e8007145e2b840058ae5068e21142ab800515c60054040866f14fe206c39389a515420034570800115ba02045508a0d15c6206c53f8015145e1b4c4e1812313a6040c2d28031004e15d2006c06d006a1694044878304e217a42c580cd012e21b428e80ad0f52044a005c00115ba001c4228a2f00b6281c570800115ba186446586c7000a2b8c3a18015145e1a0c02080930532022413380290d1d001e422800115ba2b840038ad90fce169c0028ae3131e17542fb8a2f0c760c4414a80f701f61b5a003c00515c6002c341800115ba2b8400380b30046002e570800715b61f1c0008add0166001457188450aae097c005809700c2206c215400b800a2b8c0038adb0016000456e88450aae2b843e380b3010601b4030400b886a2b92003cad7029a001472b8ae31afa2b840008d03001639b41cf800d00fe029c63f822f01763be400381031e16354c03887e1009634f4367855b062a01142b9868b057a137c773802d00ae01ec23b8c6903fd001e006802b0036011c012838b0df22b840008add001a28bc56b80dd000a2b8c0038407090a1abc27d803f0922047c07c84470612044422b402b9a7a2b840008add1c0e001472b8e6d15c60e7c68180a718fe08bc05d8d7d0b22027c517802b014a1f8402586cf1df201fc00583911c36))) (q (ReplayFast.packedGroup 4 0x16a200fc05f0cce206c40686ab124e061c0b7892b0e82007c07e81031385007e22284470fc6103c44a87f503450076002841f15ae0374570800f0036004c00180a106fa21e408a4019822a028400a81990b5100561a8834f089900160028ade801f003c0028ade801f14fc56b8ae5086a003c04b8adf0002011c56e81c10045003e56f8ae5086a007429f8ae100022b74007806b07021be40138ae30166007c00a8ae5086a14fc007806b07022b8c00e86f915b60cac56b804712f6000c56c8ae1064a1f1c030401594fe054a007c00f00560c2c0008add0052054c00c830b005200ac0a98ae300022b740238ae50a4210d400e853f15c22b5c37c81bd03820234012801515b2008440e87e70b36067416c845305f628b405e401980322b6a015c30b00022b745728435003a14fc57080b30df206f4046802505f2207420c8a0d0a3100a6185858b15c6000456e804715ca10d4195801d0a7e2b8456b897b00062b643f380290df206ec05683710cb61fc407282f913c627ac4f880b103421062014c00115ba2b841958ad7008e2b8c4bd800315b21f9c5c6897712e20c2c2c58ae50a4210d456d80b3142a007c12f81870daa14944e1805102661cdc39d89d70b7a0b7c154819d02ce05ec0bc82fb124e19e41de40258a7e0a2c046401d803a) (q (ReplayFast.packedGroup 3 0x2b64009800115ba001c506881b14fe1f14005800900062b84000800f0036001456b874f15ba039400b40098a9e00cc004400380062b740008ade80072b942908011000a003c5708ae5145e0d1c04087c50046107c56b80dd0026199c5508a99001a06242d280030fc600645728005064e00543c8808c8033026c00e4003800a107c56b80dd001e28bc570801b002603fc22a82fb033a005404d80bd06fa000a006c005001e2b845728a2f068e02043e28023083e2b5c06e80130cce19bc4d28aa1153221140068a0d003615d412b818b0bba007c572888d0031007e00f8ae5111e006200fc01f01920e9400180150332) (ReplayFast.packedGroup 1 0x22b740018ae08003000456f400380d22b7c570800f0036001456b80030e9e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8600080a000004004001000000000000010084000000490000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8600080a000004004001000000000000010084000000490000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8600080a000004004001000000000000010084000000490000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 55, 58, 86, 91, 100, 156, 170, 182, 205, 207, 215, 229, 230, 235] 0x8600080a000004004001000000000000010084000000490000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 85 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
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
    exact (j10.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
