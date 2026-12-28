import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1f637c6e8db)) (.fork (leaf 0xfe1dc39837) (leaf 0x13583a))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1f636c5d89b)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1e23bc678af)) (.fork (leaf 0x1b627c4d81b) (leaf 0x146685508))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x12781e)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1d2394718a5)) (.fork (leaf 0x14224446889) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xc6d8623e)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x18620c21803)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x102169) (leaf 0xfc5f13e0)) (leaf 0x1ae35469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x15226444809) (leaf 0x139842))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0xb6565234)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1822844f899) (leaf 0x1488e0))) (.fork (.fork (leaf 0xde1a433847) (leaf 0xed5d3254)) (leaf 0x1de37c6788f)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xd5da4246)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0x20230440841)) (.fork (leaf 0x15e2ac4782f) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x132834)) (leaf 0x1ee35c698c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 6 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(bitC h 51 0 0 (by decide)),(prev h 21 6 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(inc h 1 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(inc h 17 4 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 10 6 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1f636c6985b)) (.fork (leaf 0x1021f43a83d) (leaf 0x11862926c))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1ba36c668cb)) (leaf 0x1ee2e45b837))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0xe6dc6250)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x1aa2744a893) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xce595242)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x4207c0e81b)) (.fork (leaf 0x15e2b45588b) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x1025fd3f8)) (leaf 0x3d06e0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x10f18d) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xae15429843) (leaf 0xbf57723a)) (leaf 0x1f62f45d89b))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x5a034)) (.fork (leaf 0x16629451883) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xf4de2258)) (leaf 0x1e2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1f23a473869)) (.fork (leaf 0x1b22e44c889) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xdc5b1360)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x2023f44087d)) (.fork (leaf 0x1622bc56831) (leaf 0x1568fc))) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x10d613424)) (leaf 0x1b235c6a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(inc h 15 5 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 8 5 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(prev h 23 4 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 4 3 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 19 5 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 12 5 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 26 5 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1be36c6985b)) (.fork (leaf 0x1ee1dc33857) (leaf 0x11562326a))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1722dc5a8b3)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x2023c4778d1)) (.fork (leaf 0x1422744681d) (leaf 0x14968b514))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0xe3dc037e)) (leaf 0x1a23346288d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1d2394628a5)) (.fork (leaf 0x1a625449883) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xca58d240)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0x2642c81d0360680cc11012) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1622a452889) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xff5f73ec)) (leaf 0x1ea35469855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x1ba3546685d)) (.fork (leaf 0x19a2444688b) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xba56d236)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1822844e899) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0xf0dda256)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1422644b889) (leaf 0x13e675282))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xd95ab248)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0xca12422843) (leaf 0xb215c2a853)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1021c437869) (leaf 0x10a60d418)) (leaf 0x1ee35c63857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(prev h 14 6 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 7 4 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(low h 25 [26, 27, 29, 17, 9, 89] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 22 5 (by decide))⟩,(up h 106 [105, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 2 7 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 18 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 11 6 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 56 [55, 52, 64] (by decide)),(prev h 25 6 (by decide))⟩,(up h 107 [99, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x14622c41803) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xb255d2b8)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0xe95cb252)) (leaf 0x1de37c688cf)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1d239c63867)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x140850))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xd1d9c336)) (leaf 0x2023045c8a1))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xee19c1b827)) (.fork (leaf 0x1622bc5588f) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x1318b2)) (leaf 0x1be3646b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1be33c4f85f)) (.fork (leaf 0x19e27c4788b) (leaf 0x12be50278))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xc357f23c)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x610a212422843084)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0xf8dea25a)) (leaf 0x1c234466891)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1d239464869)) (.fork (leaf 0x1b62744d88b) (leaf 0x144681286))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xdf5b724c)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1e22c457831) (leaf 0x2b3))) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x110619268)) (leaf 0x1c23646a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(prev h 0 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(inc h 16 3 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 9 5 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 5 4 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 20 6 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 13 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(inc h 27 4 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1f63746d85b)) (.fork (leaf 0xee1cc2b837) (leaf 0x11462126a))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1de39c578a7)) (leaf 0x1ea2f45c8b5))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1de39c6786f)) (.fork (leaf 0x1422744d895) (leaf 0x148689510))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xe2dbe37a)) (leaf 0x1b633c6584b)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ea39471865)) (.fork (leaf 0x1a228448889) (leaf 0x13e84c))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xc8589310)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x19222424809)) (.fork (leaf 0x15229c52889) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xfe5f525e)) (leaf 0x1b635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1c23746a8cd)) (.fork (leaf 0x13623445883) (leaf 0x12263d272))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xb8569236)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x10ea1b)) (.fork (leaf 0x1c22844f891) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0xeedd63aa)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x1418d2))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x124898)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0xa611421803) (leaf 0xee19c2b847)) (.fork (leaf 0x1de2bc5382f) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x10116f) (leaf 0x10960b414)) (leaf 0x1ae34c4b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 14 4 (by decide))⟩,(up h 101 [103, 109, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(prev h 6 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 22 3 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(inc h 2 3 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(prev h 17 7 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(bitC h 54 0 0 (by decide)),(prev h 25 4 (by decide))⟩,(up h 107 [105, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1021fc3783f) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x10914b) (leaf 0x1d239c728e3)) (leaf 0x1ee2dc53897))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ea3945a875)) (.fork (leaf 0x13e25c4781f) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0xe7dc8250)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1de3a473867)) (.fork (leaf 0x1aa2d44c895) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x122894)) (leaf 0x1fe2fc5b8af))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x14227c1081f)) (.fork (leaf 0x1762bc5588b) (leaf 0x150870))) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x1035ff3fc)) (leaf 0x3d06e0d81aa34862054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x15e27c4888f) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xc157b2f4)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x73066)) (.fork (leaf 0x16a2a4528a3) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xf21a433849) (leaf 0x12d8aa)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1e23a472869)) (.fork (leaf 0x1b627c4e89b) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xdd5b3364)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x9e12423843) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1822c457891) (leaf 0x1578fe))) (.fork (.fork (leaf 0xf21d439855) (leaf 0x10e615428)) (leaf 0x1b235c64859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(bitC h 36 0 4 (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(inc h 15 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(prev h 23 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 4 7 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 12 7 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(prev h 26 7 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1021e43a859) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1ea3946a8c5)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x1288a0)) (leaf 0x1da3446684d)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1a626c49883) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x121812)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1d22c454889) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x130830)) (leaf 0x1ea3646a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x19a2b44888d) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xbd5732e4)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x7)) (.fork (leaf 0x1c22844e891) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xe21a433865) (leaf 0x12c828)) (leaf 0x1e2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1d239c72869)) (.fork (leaf 0x1722644a889) (leaf 0x142854))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xdb5af24a)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0x1b235c2c857)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x10c611266)) (leaf 0x1c23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 3 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 12 3 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 26 3 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1c23746d8d5)) (.fork (leaf 0x18628c41803) (leaf 0x11e635270))) (.fork (.fork (leaf 0xde14427847) (leaf 0xb4561234)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xeb5cf252)) (leaf 0x1a233c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ee39c718c7)) (.fork (leaf 0x1ae2644b893) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x123896)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1622b41882d)) (.fork (leaf 0x1de2c45782f) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x106605262)) (leaf 0x1b235c63857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1ce394718c3)) (.fork (leaf 0x12223c46889) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xc4d82302)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14c868))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0xfb5ef25c)) (leaf 0x1a233448851)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1da394668ad)) (.fork (leaf 0x1b627c4d893) (leaf 0x145683504))) (.fork (.fork (leaf 0x10615d) (leaf 0xe05b924c)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x16e2d459833) (leaf 0x2bb))) (.fork (.fork (leaf 0xf21dc39857) (leaf 0x11161b268)) (leaf 0x1b235464859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(inc h 1 2 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 16 7 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 24 5 (by decide))⟩,(up h 107 [108, 99, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(prev h 5 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 21 4 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(bitC h 45 0 2 (by decide)),(inc h 13 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 59 [60, 57, 43] (by decide)),(inc h 27 6 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1f63746d8d3)) (.fork (leaf 0xee1cc33837) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1ea3945a8a5)) (leaf 0x17a2e45a8a5))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1448d8))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xe25bd24e)) (leaf 0x1b633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1da394718a5)) (.fork (leaf 0x1a224446889) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xc758730c)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1322240c809)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xde1ac2582b) (leaf 0xfcdf23e2)) (leaf 0x1b635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1922a444809) (leaf 0x12163b272))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x11b806)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x14227c4c821) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0xee5d5254)) (leaf 0x1be33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13be704de))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xd65a5348)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0xea1942a845)) (.fork (leaf 0x17e2bc5388f) (leaf 0x153876))) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x108e0a264)) (leaf 0x1ae34c63857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 14 3 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(prev h 6 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 21] (by decide)),(prev h 21 7 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 17 6 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 10 7 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(inc h 25 3 (by decide))⟩,(up h 107 [105, 99, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1f636c6589b)) (.fork (leaf 0x1021fc3b86f) (leaf 0x13783e))) (.fork (.fork (leaf 0x10114b) (leaf 0x1b235c6a8d3)) (leaf 0x1ee2fc5b8a7))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x14227c4d897) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0xe75c7250)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1d239c718a7)) (.fork (leaf 0x16a2744c895) (leaf 0x13766727e))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xcf597242)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1762b45588b) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x102dfe3fa)) (leaf 0x3d06e0d81aa3484a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x15e2444788b) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xae15429813) (leaf 0xc05792f0)) (leaf 0x1f62fc5d8b3))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x6a054)) (.fork (leaf 0x1c62cc51883) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xe21a433829) (leaf 0xf5de4258)) (leaf 0x1c234467891)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1d239c54869)) (.fork (leaf 0x13e2744d893) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xdcdb2362)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x102145) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1e22c4578a9) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x10de14426)) (leaf 0x1c23646b859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(inc h 15 6 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(inc h 8 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(prev h 23 5 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(prev h 4 5 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 19 7 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 12 6 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 26 6 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1f637c6d89b)) (.fork (leaf 0x1021e43b869) (leaf 0x13683c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ba354668c5)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x2023c4768b1)) (.fork (leaf 0x13a2544681d) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xe45c1380)) (leaf 0x1ba3446684d)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x16625c49883) (leaf 0x13466127c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xcb58f240)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x7e0e41b833) (leaf 0xba1540e815)) (.fork (leaf 0x1d22a452889) (leaf 0x14e86c))) (.fork (.fork (leaf 0xe21b435865) (leaf 0xffdf83ee)) (leaf 0x1ba3646a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ba3344e85d)) (.fork (leaf 0x19a2b44688b) (leaf 0x125643274))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xbc5712e0)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x5)) (.fork (leaf 0x1422744c821) (leaf 0x14a864))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xf1ddc256)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1d239c728c9)) (.fork (leaf 0x1b22644b889) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x12581a)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0xee1cc2b853)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x15587a))) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x10ae0e41a)) (leaf 0x1ee35c4b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(prev h 14 7 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 7 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 31] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(prev h 22 6 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 3 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 18 6 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 25 7 (by decide))⟩,(up h 107 [123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x14624c41803) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xb355f2bc)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1478de))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xea5cd252)) (leaf 0x1be3446784f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x13e2644b893) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xd2d9e33a)) (leaf 0x1a631c61883))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xda1ac1682b)) (.fork (leaf 0x1622bc5582f) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x105e04262)) (leaf 0x1ee3646b8c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x202384688a1)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xc3d802fe)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x640a813024043084)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x12e8ac)) (leaf 0x1e234466891)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1762744d81b) (leaf 0x144e82502))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xdfdb824c)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0xce15c23843) (leaf 0x1ee35c5b897)) (.fork (leaf 0x16e2d4598a3) (leaf 0x2b7))) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x110e1a268)) (leaf 0x1c23646a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 0 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 16 5 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(prev h 9 7 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 87 [88, 85, 23] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 24 4 (by decide))⟩,(up h 107 [108, 99, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(prev h 5 5 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 13 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(inc h 27 5 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1f637c6d8d3)) (.fork (leaf 0xfe1dc2b837) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xd613425843) (leaf 0x17a2ec568ab)) (leaf 0x17a2d452895))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1fe3bc678af)) (.fork (leaf 0x17a2844e895) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xe35bf37c)) (leaf 0x1ba3346584d)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ca38c52865)) (.fork (leaf 0x340580a012223846010) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x120890)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xba1340e80d)) (.fork (leaf 0x1722a453889) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xfedf63ea)) (leaf 0x1ea3646a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x13623c45883) (leaf 0x12363f272))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0xb956b236)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1822844f821) (leaf 0x159eac292))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x12b8a6)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x110197) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xd85a9248)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0xa612c21803) (leaf 0xde1ac2784b)) (.fork (leaf 0x1de2bc4782f) (leaf 0x154878))) (.fork (.fork (leaf 0x10c16f) (leaf 0x109e0c416)) (leaf 0x1ee37c6b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(prev h 14 5 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 22 4 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(inc h 2 5 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 11 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(bitC h 54 0 5 (by decide)),(prev h 25 5 (by decide))⟩,(up h 107 [111, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x2022043f841) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xb155b2b4)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1f23dc738d7)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xea19422825) (leaf 0x129822)) (leaf 0x1a233c6588f)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1ee3a473867)) (.fork (leaf 0x16a2744a815) (leaf 0x13866927e))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xd159b244)) (leaf 0x2023045f8a1))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x15a29416825)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x103e003fe)) (leaf 0x1be3646b8c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x19e2bc4888f) (leaf 0x13c848))) (.fork (.fork (leaf 0xe615429813) (leaf 0x11e88c)) (leaf 0x1f62ec5989b))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x79072)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0xf7de825a)) (leaf 0x1e2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1b62744d893) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x12689c)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0xce15c24847) (leaf 0x17a2d44e895)) (.fork (leaf 0x1e22c457891) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x1348b8)) (leaf 0x1f23646b859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(prev h 0 3 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 9 4 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(prev h 23 7 (by decide))⟩,(up h 107 [108, 111, 99] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 20 4 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1b634c6589b)) (.fork (leaf 0x102a03) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x1de39c678c7)) (leaf 0x17e2e45b897))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1f23d4728b5)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14c691520))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xe65c5250)) (leaf 0x19a3144684d)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x16a2644a893) (leaf 0x13f84e))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xcd593242)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x13e25c0f817)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1da1b435865) (leaf 0x101dfc260)) (leaf 0x1b23544a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1c237c6789f)) (.fork (leaf 0x19a2744680d) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x11d80a)) (leaf 0x17a2ec5589b))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x4e01c)) (.fork (leaf 0x1822844e821) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xf3de0258)) (leaf 0x1a233c66851)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1e23a473869)) (.fork (leaf 0x1722844c889) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xdbdb035e)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0x2023c440871)) (.fork (leaf 0x1622bc568a9) (leaf 0x185703604))) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x10ce12422)) (leaf 0x1f23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 15 4 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 8 3 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(inc h 23 3 (by decide))⟩,(up h 106 [108, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 19 3 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(prev h 12 4 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 26 4 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x15224444809) (leaf 0x11f637270))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xb5563234)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x7a0c41682b) (leaf 0x1ee35c5b877)) (.fork (leaf 0x14227c4e891) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x12a8a4)) (leaf 0x1be33c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ce38c63867)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xd4da2246)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x10413f) (leaf 0xee1cc1b833)) (.fork (leaf 0x1de2bc558a7) (leaf 0x152874))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x107607262)) (leaf 0x1b235c4b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1da3a4728e3)) (.fork (leaf 0x16224447889) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x11f88e)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x12620c09803)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0xfbdf025c)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1b627c4d88b) (leaf 0x145e84506))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xe0dba24c)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0xb212423809) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1762d459893) (leaf 0x2bf))) (.fork (.fork (leaf 0xfe1dc39867) (leaf 0x111e1c268)) (leaf 0x1f23646a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(inc h 1 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 30] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 10 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(bitC h 30 0 1 (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 87 [85, 83, 119] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 24 7 (by decide))⟩,(up h 107 [108, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 21 5 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 13 7 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 59 [57, 63, 51] (by decide)),(inc h 27 7 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1be3746d85b)) (.fork (leaf 0xee1cc33857) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xd212422809) (leaf 0x17a2d4568a5)) (leaf 0x16a2cc52895))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1b62ec4d893) (leaf 0x144858))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x12789e)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x16224446889) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xc758723e)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x12222408809)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xde1b43584b) (leaf 0xfcdf225c)) (leaf 0x1b6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x19226444809) (leaf 0x1398c2))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xb6d66234)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1c22844f899) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xde1a433827) (leaf 0xeddd4254)) (leaf 0x1de37c6784f)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ee39c63867)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xd5da4346)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xba15426845)) (.fork (leaf 0x1de2bc5582f) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1de1bc3382f) (leaf 0x1328b4)) (leaf 0x1ae34c63897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 6 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 37] (by decide)),(inc h 21 7 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(inc h 1 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(inc h 17 5 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(prev h 10 6 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1b634c4d85b)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0x1be36c678cb)) (leaf 0x17e2dc53897))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xea1a432825) (leaf 0xe6dc638a)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x1d239c718c7)) (.fork (leaf 0x1aa2d44a893) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xced96242)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1762b4558a3) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xe21b43282d) (leaf 0x102dfe260)) (leaf 0x3d06c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1be36c6b89f)) (.fork (leaf 0x13e2444788b) (leaf 0x128649276))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xbfd782ee)) (leaf 0x17e2ec5989b))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x5d03a)) (.fork (leaf 0x1c629451883) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xe21a433849) (leaf 0xf55e3258)) (leaf 0x1a233c64851)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1d239c64869)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xdcdb224a)) (leaf 0x1ce33c63847))) (.fork (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x2023fc4087f)) (.fork (leaf 0x1822c4578a9) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x10de14266)) (leaf 0x1c23646b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(prev h 15 5 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 8 6 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(inc h 23 5 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(prev h 4 4 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 19 6 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 12 6 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩,⟨⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 26 6 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x106a0b) (leaf 0x115623444))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x17a2ec5a8b3)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x2023c4768d1)) (.fork (leaf 0x1ba2844e81d) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0xe45c124e)) (leaf 0x1da374688cd)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1da39452865)) (.fork (leaf 0x13625c49883) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xcad8e240)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x103133) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1722a452889) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xffdf825e)) (leaf 0x1aa34c4a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1fa3746a89d)) (.fork (leaf 0x19a2744688b) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xbbd702de)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x2023fc60881)) (.fork (leaf 0x1c22844e899) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xf15db256)) (leaf 0x3b86f0d019e3286308e)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1722644b889) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xd9dac248)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0xea1cc2a853)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1021c437831) (leaf 0x10ae0e264)) (leaf 0x1ae31c4b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 14 7 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 7 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 1 (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 22 6 (by decide))⟩,(up h 106 [105, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 3 3 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 18 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 11 7 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 56 [55, 64, 24] (by decide)),(inc h 25 7 (by decide))⟩,(up h 107 [99, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x18622c41803) (leaf 0x138840))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xb2d5e2ba)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14785e))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0xe9dcc252)) (leaf 0x1be3446788f)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1d239c53867)) (.fork (leaf 0x10e195) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xd259d338)) (leaf 0x202304588a1))) (.fork (.fork (.fork (leaf 0x820fc1781f) (leaf 0x620bc1682b)) (.fork (leaf 0x1de2c4578ab) (leaf 0x1518f2))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x105603262)) (leaf 0x1be3646b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x2023846f8d9)) (.fork (leaf 0x19e2bc4788b) (leaf 0x12c651278))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xc357f2fc)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x2402803004003004)) (.fork (leaf 0x1ca2d452825) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xe21a432829) (leaf 0xf95eb25a)) (leaf 0x1c234466851)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1d239454869)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xdf5b736c)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1be35c4f897)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x2b5))) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x110619430)) (leaf 0x1c23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(prev h 0 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 16 4 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 9 6 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 24 3 (by decide))⟩,(up h 107 [108, 111, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(prev h 5 4 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(inc h 20 7 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(prev h 13 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(prev h 27 4 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ba36c4d85b)) (.fork (leaf 0xfe1dc33837) (leaf 0x114621440))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1ee39c5b8a7)) (leaf 0x1722d452895))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1de39c5786f)) (.fork (leaf 0x17a2744d88d) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xe35bf24e)) (leaf 0x1da374668cb)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ca38c62865)) (.fork (leaf 0x1a22c448889) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x120810)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1622a453889) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xfedf625e)) (leaf 0x1b635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1c23746a89d)) (.fork (leaf 0x15623445883) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xb8d6a236)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x110a1f)) (.fork (leaf 0x14227c48821) (leaf 0x149862))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0x12b826)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x10d197) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xd7da8248)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x9611c21803) (leaf 0xda1ac2684b)) (.fork (leaf 0x17e2bc4782f) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x10a16f) (leaf 0x109e0c264)) (leaf 0x1be35c63897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 78 [77, 70, 94] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 14 5 (by decide))⟩,(up h 102 [101, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 22 4 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(inc h 2 4 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 11 3 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(bitC h 54 0 4 (by decide)),(inc h 25 5 (by decide))⟩,(up h 107 [111, 99, 75] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0xb0d5a2b2)) (leaf 0x1ee2dc4b837))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ea3545a875)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xe7dc838e)) (leaf 0x3b06e0d019a3286208c)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1aa2d44e895) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xd0d9a244)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0xda19416825)) (.fork (leaf 0x1762bc5582b) (leaf 0x1508f0))) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x103e00260)) (leaf 0x3d06e0d81aa34862094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1be35c6789f)) (.fork (leaf 0x19e27c4888f) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xe615429843) (leaf 0x11e80c)) (leaf 0x1f62ec598ab))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x7506a)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x160eba296))) (.fork (.fork (leaf 0xf21a433829) (leaf 0xf75e725a)) (leaf 0x1c2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1762744d893) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x12681c)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0xae12423843) (leaf 0x1de33c5788f)) (.fork (leaf 0x1822c457831) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x134838)) (leaf 0x1f23646b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(prev h 0 2 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(prev h 15 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 9 3 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(inc h 23 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 20 3 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1f636c698cb)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x11762726c))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1be35c678c7)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x1f23d4728d5)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1021842e859) (leaf 0xe5dc4250)) (leaf 0x1a23344684d)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x121892)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0xbe15c0f817)) (.fork (leaf 0x1d22e454889) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x1308b0)) (leaf 0x1ea3646a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1c237c6d89f)) (.fork (leaf 0x19a2b44e88d) (leaf 0x126645274))) (.fork (.fork (leaf 0xe214426811) (leaf 0xbdd742e6)) (leaf 0x1f62fc5e8bb))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x87)) (.fork (leaf 0x14227448821) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xf21a433865) (leaf 0x12c8a8)) (leaf 0x1a233c66891)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1b22644a889) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0xdbdb024a)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0x20238440861)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x10ce12266)) (leaf 0x1b235c6a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 15 3 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(prev h 3 7 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(inc h 12 4 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 26 4 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1c23746d8cd)) (.fork (leaf 0x13224444809) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xb4d62234)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ee39c5b877)) (.fork (leaf 0x14227c4e899) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x12a824)) (leaf 0x1be33c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ee39c71867)) (.fork (leaf 0x16e27c4c897) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xd45a1246)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0x27c2f83f04007e0e81b02e) (leaf 0x1622bc1882f)) (.fork (leaf 0x15e2ac5388f) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x106e06262)) (leaf 0x1ee3646b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1ce394718a3)) (.fork (leaf 0x14224447889) (leaf 0x13d84a))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x11f80e)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x11620c05803)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0xfb5ef3dc)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1da3946686d)) (.fork (leaf 0x17627c4d88b) (leaf 0x145e84286))) (.fork (.fork (leaf 0x10c15d) (leaf 0xe05b9370)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1762d4598a3) (leaf 0x2bd))) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x11161b434)) (leaf 0x1f23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(inc h 1 3 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 10 3 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(low h 31 [32, 29, 27, 23, 63, 95] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(inc h 24 6 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(prev h 21 4 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(bitC h 45 0 5 (by decide)),(prev h 13 6 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(prev h 27 6 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ba36c6989b)) (.fork (leaf 0x1ee1dc39867) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x17e2dc578a7)) (leaf 0x17a2e45a895))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1de39c678af)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x148689288))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xe2dbe24e)) (leaf 0x1b633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1da39471865)) (.fork (leaf 0x16228448889) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xc7d8830e)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x15222414809)) (.fork (leaf 0x16e2bc53827) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x12f82e)) (leaf 0x1b635469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ba36c6685d)) (.fork (leaf 0x11e23445883) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xb7d68236)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1822844f891) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xee5d53a8)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x16e27c4b817) (leaf 0x141852))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x124818)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x9611421803) (leaf 0xbe15c27847)) (.fork (leaf 0x15e29c4782f) (leaf 0x1538f6))) (.fork (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x10960b264)) (leaf 0x1ee35c69857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 14 4 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(prev h 6 6 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(inc h 2 2 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(prev h 17 6 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 25 4 (by decide))⟩,(up h 107 [105, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1f636c6585b)) (.fork (leaf 0x1021fc3785f) (leaf 0x1378be))) (.fork (.fork (leaf 0x10314b) (leaf 0x1ba36c6a8d3)) (leaf 0x1ee2fc5b897))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14685c))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0xe75c738c)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1aa2744c895) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x122814)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1422741081d)) (.fork (leaf 0x1762bc558a3) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xda1942682d) (leaf 0x1035ff260)) (leaf 0x3706c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1be36c6789f)) (.fork (leaf 0x19e2444788b) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xc0d7a2f2)) (leaf 0x17e2ec5589b))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x72064)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14b866))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x12d82a)) (leaf 0x1e234467891)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1e23a4728a9)) (.fork (leaf 0x17627c4e89b) (leaf 0x14267d284))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xdd5b324a)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x103145) (leaf 0x1da3345688d)) (.fork (leaf 0x1622bc54831) (leaf 0x15787e))) (.fork (.fork (leaf 0xf21d439865) (leaf 0x10e615266)) (leaf 0x1f23646b8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(bitC h 36 0 1 (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(prev h 15 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 23 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(prev h 4 6 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(filled h 49 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 12 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(bitC h 33 0 1 (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(inc h 26 7 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1f637c6d85b)) (.fork (leaf 0x1021e43a869) (leaf 0x1368bc))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1da394668c5)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x2023c4688b1)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14585a))) (.fork (.fork (leaf 0x10aa13) (leaf 0x128820)) (leaf 0x1da3446688d)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1a625c49883) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xcbd9031e)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x13a2540e815)) (.fork (leaf 0x1722c454889) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x1005f93f0)) (leaf 0x1b235462895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x19a2744888d) (leaf 0x125643484))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xbcd722e2)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x85)) (.fork (leaf 0x1822844e891) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xf25dd256)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1d239c728a9)) (.fork (leaf 0x1422644a889) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x12589a)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0x1b23542c855)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1558fa))) (.fork (.fork (leaf 0xea1cc29833) (leaf 0x133836)) (leaf 0x3d86f0d81ae34863096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(pinD h 15 0 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 7 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(prev h 22 7 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 3 5 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 18 7 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 57 [58, 41, 25] (by decide)),(pinD h 26 0 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x18624c41803) (leaf 0x11de34270))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x11a804)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xeadce252)) (leaf 0x1de3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1de39c71867)) (.fork (leaf 0x16e2644b893) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x123816)) (leaf 0x1c631c61883))) (.fork (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xde1ac1782b)) (.fork (leaf 0x1622bc4782f) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0x105e04406)) (leaf 0x1b235c63897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x19e2bc4780f) (leaf 0x12d653278))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xc4581300)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xf21a432849) (leaf 0xfadee25c)) (leaf 0x1e234466851)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x17627c4d893) (leaf 0x145683286))) (.fork (.fork (leaf 0x2b83703e0600ba1682a04c) (leaf 0xdfdb836e)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0xce15c27847) (leaf 0x14227c4e89b)) (.fork (leaf 0x16e2d459893) (leaf 0x2b9))) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x110e1a432)) (leaf 0x1f23646a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 16 6 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(prev h 24 4 (by decide))⟩,(up h 107 [108, 99, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(prev h 5 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 21 3 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 42, 38, 62, 110] (by decide)),(prev h 13 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(prev h 27 5 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1be36c6989b)) (.fork (leaf 0xee19c2b837) (leaf 0x114e22442))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x17e2ec578ab)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1de33c5786f)) (.fork (leaf 0x1422744a81d) (leaf 0x14968b288))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xe3dc024e)) (leaf 0x1ba344668c5)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1da3a4728a5)) (.fork (leaf 0x12e25449883) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xc9d8c240)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x13a2340e80d)) (.fork (leaf 0x1d22a453889) (leaf 0x168eca592))) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xff5f725e)) (leaf 0x1ea35469895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1ba3546689d)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13a844))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xb9d6c236)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1c22844f821) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0xf05d9256)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x13225c4a889) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xd8daa248)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1a233c2884f)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1021c43786d) (leaf 0x10a60d264)) (leaf 0x1be35c4b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 14 6 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 7 3 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 22 5 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(inc h 2 6 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 18 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 11 5 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 56 [55, 54, 64] (by decide)),(inc h 25 6 (by decide))⟩,(up h 107 [111, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x12622c41803) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0xb1d5c2b6)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1f23dc738b7)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x1298a2)) (leaf 0x1be344678c7)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1d239c638a7)) (.fork (leaf 0x1aa2d44a815) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xd1d9c244)) (leaf 0x2023045e8a1))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xde19c17827)) (.fork (leaf 0x1622bc558a7) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x131832)) (leaf 0x1ee37c6c8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1fe37c6789f)) (.fork (leaf 0x15e27c4788b) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xc2d7e23c)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x2102202402803004)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0xf85e925a)) (leaf 0x1a233464851)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1f23a472869)) (.fork (leaf 0x1762744d88b) (leaf 0x1438d6))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xdedb624c)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0xae13c23843) (leaf 0x1ea3545a895)) (.fork (leaf 0x1622bc48831) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x10fe18268)) (leaf 0x1b235c4c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(prev h 0 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 103 [104, 99, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 9 5 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 5 3 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 20 5 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 13 3 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(inc h 27 3 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1b634c6585b)) (.fork (leaf 0x104a07) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1a233c668cb)) (leaf 0x1ee2e45b897))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xea1b434865) (leaf 0xe65c5388)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x16a2744a893) (leaf 0x13666527e))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xcdd94242)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0xee15c1b817)) (.fork (leaf 0x1762bc568ab) (leaf 0x14f86e))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x1025fd260)) (leaf 0x3d06e0d81aa3104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x13b846))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x11d88a)) (leaf 0x1f62f45d8ab))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x4f01e)) (.fork (leaf 0x15629451883) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xd219c32829) (leaf 0xf45e1258)) (leaf 0x1c2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1b22844c889) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xdc5b124a)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x18a1942a845) (leaf 0x2023e440879)) (.fork (leaf 0x1622bc56891) (leaf 0x15687c))) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x10d613266)) (leaf 0x1b235c6a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(prev h 15 4 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 8 4 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 23 4 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 19 4 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 12 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 26 5 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x19224444809) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xb5d64234)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x2023e47b8d9)) (.fork (leaf 0x14227c4e821) (leaf 0x148860))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0xecdd2254)) (leaf 0x19e31c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ce38c53867)) (.fork (leaf 0x16e27c4b893) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xd55a3246)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x10b13f) (leaf 0x1722dc1c837)) (.fork (leaf 0x15e2ac5382f) (leaf 0x1528f4))) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x10760740c)) (leaf 0x1be35c69857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1d2394718c5)) (.fork (leaf 0x1a224447889) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xc658523e)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x14620c11803)) (.fork (leaf 0x16e2bc538a3) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0xfbdf03de)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1e23bc738af)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x146685286))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0xe0dba372)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0xd212423809) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1762dc598a3) (leaf 0x63e))) (.fork (.fork (leaf 0xfe1dc39857) (leaf 0x111e1c436)) (leaf 0x1b23544c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(inc h 1 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 17 3 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 10 5 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(bitC h 30 0 5 (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(prev h 24 7 (by decide))⟩,(up h 107 [105, 111, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 6 3 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(prev h 21 5 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(prev h 13 7 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(finish h)⟩⟩,⟨⟨(up h 59 [57, 63, 43] (by decide)),(prev h 27 7 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17ec2b34431927210c221dc90f070d10e63a889eb0e9d10de3908a1f0e3d10d63f589788867373418c8dce88631614316442f90ce20ba216c7570eb225e2214c6e312d107460e882a4884f1b6c3a344258e92287c3a3442185aa101c36a874e80df01bc257896487df08441f7441b876a0edc2e7441982320d3220bc5810b9d105615d82b705a1104e327840688171d2c50e874e880f1d6c3aa82d488030814152887b12cd0fee20283d887eb215c430897887e31f6c1f843f3907e20e44bc427d84f609f415143f18fbe0b521f7c20d05450fae2ec8a090ba50f9e20284070c650f76257895d017e0f5e07080e305a10f5620483d887a70f641e8c27704ea0a8a1e7c95d05de01ac05b43cd84da09ac15143cb9bde37fa194c32918990f261948c4a878f0ca462443a98652311a1d3c329188903360668b64874b03345b143a3819a2d821cec0cd16bd0e6e0668b5c86430c845ab439986422d521cac32116a50e061908b5086ff0c845a7432386462ce21bec323166d0dee1918b3486f30c8c599437786462cc21bac33915a10dce19c8ace86c30ce4566435f86722b2a1aec32b155d0cc61988a9e86b70cc454e433386662a4219ec333151d0c9e540833d064e29ca1acc33d14dd0d2e4ab84b0868b255c22f404b92b2012a1a1c82d144620c2139c27305450cfe2a3854912f10cee36488d50df10cd617b84a30f0a126a197c0d912bd0cb662f86e318c10ca6620800118850c9631d863d0c7e190416a87710eea25e201bc95f01aa00dc06d4323965a0be459743219696161c5a6431f967626b459e40cd96b20bf45ad40c79602031c581400b80162c4c5808b03063e002c19b8339162603345608ad115c6002c58a8af915d90c7e56a89a515ad03365818b01156e267455c400b867e033419c8ad3066e2b1419a8ab506622a941918321064a0ca4196831f001637f46fd8a348017002c521431f863e2942196c32d14b50ca61948a68864b0c9453c432186422a22191c32f152d033619c833706560cc41998ae715d22b5456b8ad115822b0c55b8ab915622a7c54880cd064e0c8c5388a7314da29840908a5e819b2a0453d8a7d019a0cea19fcafd15d90cf619e8a5d05da297a19ec32314c10cee293895e86732b1c17d8ac8866f0cac19a8ab286570cdc19c832b064e0c8c5418a8514fa29c45398a6d14c2047c52f433986662a4a19bc33115410cd619a8333065e2a5219ac33115450cce545800315190cc654c82f715350cbe190832b150d0c86192832114ed0c96194832514cd0ca6196832914b10cb6196832f1bf637e4519432f80162902196c31f149d0cae190832714e90c86192832114c90c96194832514ad0ca6194832b1bf237dc518432b801628fa194c31f14990c9e190832314c50c86192832114a90c9619283271bee37d45174327801628f2192c31f14950c8e1908a5306460c946f98df114550c960058a3886470c7c523432186420c8c6fa8df314590c8e0058a3a8643292418fc9591489002e4aa8a36801300244f1800a863700244f0800a863300244ef800a862f00244ee800a85ff00244ed800a800f00244e0800a800b00144c4800685fb00144c3800685f700144c28006800700144c18006800300044c0800285f300044bf800285ef00044be800285db00044bd800285ab256c4ab897485a325644aa8972854b255c4ad8970854725544ac896e853f002c4a980088533253400542979282002a14ac917001509fe488800a84b721d400542438dea001a11ec6f3000d08ae378800684531bac003421d8dd2001a109c6e7000d082e3728006840b1aec00142038d72000a100c6b7000507fe35a800283fb1acc00541fb8d62002a0f9c6af0015079e2cd800683c7166400341df8b2e001a0eec595000d076e2c8800683b3163c00341d78b1a001a0eac58b000d07462b18002839b138400341cb89be001a0e4c4dd000d071e26d8006838b136400341c189ae001a0dfc4d5000d06f626980068377134400341a1899e001a0ccc4990005065e24b8002832b125400141938926000a0c8c48f000505fe245800682fb12240034163890e001a0b0c485000d050e2408006828311fc003412b88fa001a094c47b000d049e23c8006824b113400141238896000a090c4490005047e2238002823b001c22280048237001c22180048217001c22080048213001c21e8004820f001c21d80048203000c21c800081ff000c21b800081fb000c21a800081e3000c218800081df000c217800081d70024216800a81a710a400440c188420022058c419001102be1e980088157081400240a984060012053c201000902960ff8004814707f4002409d83f60012046c1cd0001022e0e58000811304a40024087824a0012042c1230009020e09080048103047c002407182020002034c0ff0001019607e800080c7023400240618116001202fc0890009016e043800480b3021400240578106001202ac0810009014e031800080a30184000404f80be0002020c057000900de02a8004805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0xcea1fdc3fb12d919a62f3818116322c5c2a2855d01e625721c3c38712d5199e15689c9055d018628185fd0669015602f80550555015e02b806105551866158899b0555185e4b0861913de185a004c6ab00122434437895081b3036406e408f85f6023a1f0c3e112d9198e1ec896c87c70f8c4b6434d869a25a230ac61512c1184e30989608ca7000435e4317862e2462327c89912cd193646389688c97233c4b446278632250a311c0050df118864628968884723344b4431b8636108a05dc0bb12b9187e33a89628c371e9c4b246118f4625920e7c001039d132603f895b0991183e3d289648b3b0bfc43b410385f2040a14dc29b12c90c7617f831c853b0a744b2456785fa167205ac0b512b902fe05f895c816f02dc4ae40b98172257205ec0bd12b900ae176802a86ab0d544b4435386a625a21a8c35112d10176001805c871f0e3c4b54389871225aa1c6c38d12d50e2e1c5896a83870be42b34007800e070a1c8c39112d5178644d89668bbf22744b345dd913e259a2ecc31b129d174e00489508b8b19dc4b145ad8c2225822c4c89512cd035e06b895e81ab03544af43db87b625b2299c53312bd126e17b849a8a6f14dc4af452d8a5a257a29ac53512bd14be297895e8a6319e44b1442b8a62257a1bdc67312c50da6337896286c70024215436186c60da44bb433386f60d845908b2316322c5c576895d01d2257c5808b0715e20ccc56a850115ad0d861b08b010b1225745768af106662b5404b8ad68b43340c2488d048b37258c3388a0f0ce9166610a821b05450c864b4840f12d204641904597905628844184595973217845cd459390ce1bf43a740db81b6257a227c2ed0dfe11cc227459192ba025407380b88b1f1fcc3fd89788b1b0e3c4b5452b8a5629fa1b0c3611615136e26d8dc28b17136c6e0458986c22c3228dc51b1555145628a8aba8aef259436688510f4115b64b084a90ad3258431f861484a732c41298cb28acb2fac3218bec8ac7340c3f08d048ac31c9c01d895c8abf1c2410b882c8abb17bc0c482d5000a0b422adcc27067230922accbf917d626fc5f6455799621d7465945558fea25e22a9c95d016e268405a45518d3e19ba2a4c00104c214422a3c4ff0cdd0ede48483b712d114fe0fb83548a7b04641a9453b876a0e1a287c4070a1e0b521c3c38f13960e1a292c7dd0fb225e226cc781095f0fec4b64373895e0d764ae80bf131a02ea1a7c3bd02620e4a19cc6a312c50cde262852c865f16142e7432b85a61f844b24323869e25a2190c3c109b10c7e176844e84af258430c8a050c29037e3c28783054903364af832f1336037a063c2b9056a25da061ccb104ae32ca050c82f144e20aa005c31f0a760334190833116920c8c1b9835d00160cac19b833916522c5c5958ad515da030c56a8b17154e02844ae40c3955e2b0c0638ad715aa2c6458b8ab71572030c292895e818f2b4455f8acf15ca2be40638b0e86bb0d7456f8aed15e90dce576837315f22c440058b2a8a7704dc5b9431f970a2e0c29d831f16e914ee1988b4507320e941bec13716e10cc61be853b06c22c44198837315f514ee593836116162c045818b25163226a458b436186622bd45764333864e2b6a198c32706ba2b82193c3610a7614f419883330a560c9a29ec51b155914ee28a8abc8a5729ec23b8a7c8a5330cc0038c348a4f31b40028c6e8a4731ec3848c7c8a4314844af8d35062634ca290cd3310e234d228fc9671b2e23ec6ca44db9b7e136c6de451d9bbe0c6c6f043759bce00246f4437386ba2b941ba8515066e2b021aec3730a3a146c1ae451d8a2a2afa28dcaa712c22aa4037895c826f2d9c5b4813712d50cb6630832d12d207e462f45198ae2184228bc5850d3218d228acab700fe2ae2289c2d505f60b42288c1ef042a073a287c6c70e511436426884912f1142e31f863d080d14263b3897889eb1d1c3a8846b09e20b543b0897889e31d7c27844f38c2e2582278c76505a90d9e6bc83671af513be4b0817f05aa076c0ef861289db174c270817f05a913ae4b3889b14322272274c4df0ca210b2273c79f12c91396307896089c7062c4bb44e18b9e07542e944df8ca6195c20344dd8d4e15fc2e742739a06341422b87fd12c909be137827289b7135c4b343df87be25b2051c2a701460ab226cc1f70699135e494896089ab1a1c4ae80390171134e4b583a102660e22268c397073e25da267c76f0ef20b520ddc95f0a6206ec29644c78f42259225ac89712cd12c66bc88d91af512b61f882a909571fe43ff82d4894f20cc5008834894b25ac1c789cd071112861aa89af069d127e42c886512f112660f682c7055106a65f581a917d9125e30085ff092b1c0415244938b0a25a2248c7ef0fd20b52247c64d12f112365cf8bb48917219c41b4489897618ca06ec0dd12bd121e4b1859f0cf112164b5848387661172240c7a912c911fe3708907084911f64b5847b876a117223cc57f0c59117e4648a1d119911761c3896a88b736a418b8daa838306840e0853888b31bf441944579a060af4682445581be257a06cc95f1332036203fc07f098e257a229ccd519d5113669f82ff1a81111e6e4844688971b344b3444993a60f82219c4331ba5111e2198dd0888b234c46889788887232c4b441d1840a0742220c63d0c6d10fe3688966887b) (ReplayFast.packedGroup 6 0x131423a852c88a3114418f48758af218f431a487383ce076431a48718d9a215e39081610e5121564b286cd124e131a429c4c1093521464b282d507e212a430d484f92ca12a438f484d8b5a0714279484b92ce1e743d743c388160f0a424c7fb054d15de4b289270aed121e34084868133026404d82a2908b0a9440d831e9083063c0c68730907f15bc4798588907315f431a464992ba00d407b80b888f704c423d4645876e0ecc3a340fb880e192432240f981f603e44bb483186d2283430f4825920e0cba40dc5a90b4e0a92409c5ab0711201609982a28ff701fc03e852c8fe70c1c04a82e08d2f1a5c35284448b4b06ec215817d0f39117e22f896889db1d1c3a5821309d9168e2d285a3054904b60968102878725a408c840f06421d3c3a581f907860d323f8c9650946249c38f47e992ce249c366864e8e3f2594366871e888315f422047d185aa101c36b87508f5f259c2ee85df0d921eb62b782d48457177c11584b48f5320ec42184448f4f142c20387a58ade184a3d1c87910f60a923d0c6c30ca51e7e25d863f0f2318dc50586328cdb1b04336417990f21e420bac17502f210523cec8d511ae0b523cdc6c30cd91e46362866c8f1f0e244db83908f1b074c0e74781805e026c097802a8ef307d40e7477180ca198a3b7c96d0812198c3b4c18f031a0a8a3b3c6970cfa187a3b2c16b02de10523b1c1af0c3d1d7e0a689b3029d1d260b5816f05a11286250896889af135c4b34031806204ec015474389ee126a39bc2f310a22592398c21f04420a8a322c42d0c8a101a397c6db0ca51cae6878d1108ae33dc66c8ce28e3f259441e84c68e3b258c2cf86810b891c2e4b185a90a0a0da237cc95d017e265405c46f792d2103c08b834c8deb2574079868f80da02ea345cd591ad50f1e6a68d2b078d1a266838d188d070e9c67c467f99be33e233cccdf19e519de65b8ccc8ceb0cb46504673991a3282294cc8d194d148e29485228ce32fc4602466f97e2302a2c0c39b17b515ce5e38bda8abb2f1c5f0437f86fe2ed209bc1371721156e5bc8b908a4f04dc5c5451f96f22e2a28ec5130d123422289c3a70d0633d21d3c3a70cfe33821d3c3950cf2333a1cac35f0ab632e21afc32d0a4e328a196c32d06be0e541d38c56865b0cb4647435f899a0d7c33b8c1c899b133433a8c06899b12cc3398bf289670e6c3388bdc87370e6c3378bc887370dfc2b98bb686ff09741cd8ba084bb04dc1bf8b8c826f0ddc09b8b7a84b309743b1876904b2144a21ec5e70302157220fc5a710f60be42c0856b087910764a584cc86b32524259404d883e01320f2c41d03c90c9e1938b0706b2147c58f4377864e0ddc28e8b0889b71a2c26d445b88b61a3a379c68b0d1d1bc66bb8d868ddf35d46c346ed9aee3612375cd751b091ba66a98d648dcf354c6b146e59a461452371cd011a291b4e67f8d148da3340468946cf99fe344a35fccd519d91af66568cc28d7732bc66146b9995e331235bc3a919310ca660883288d6b304c19446b397d22ff2358cbe717f91abe5f48bfe8d5b2ef45e946ab977e2f52005c00b17591a8e0058baa864f1a8c1938adc8d472b6457943759bae0dd21d2cdd506e90e666eb8dda86fb37546ed433186622e521adc3311725002e198800b172d0cce1ad8b7c86631a8c1be83a507320ccc1988b468d470d6c5c0469186b62dfa1bacdd906e910ce6e5843289b736ec26d468f9b72136a2c5cdb70b151a366da858a88b7364c22d468b9b22116a295cd8f0a5514866c6852a8a37362c28d45159a6214521e4cd2f07911136696844d0a4234e2226c44d1a891a26678868399ba19fe6658679996a156e64f8527865a322a1d4cc5d07510e8e62d83a2873b31641ce452398aa0e52196c3a70a46149c629832d18c5149e2938c708a47148c63f432998460ca21c0cc2107010de660f83788a53306c1af43a78cee0e9c2948c190ab630a2294c529186d19de601867597de19ce5ec8671978a19be5d98573973a0e6e5c4837f826e2dda1bbcb1d06b104de28f813707360dfc59f8b1b06ed04de09b8b6a8a3f2c1428ecad915dd0cf6536833c879729ac19e437587960dd428e8de486eb0dd46f643cb8796147c28e8de28a3f0dd46f5445b88b6369c28f8d9c88b7116c6d8452b8a56369428f8d9a8a57116c6d7451b8a36368c28f8d988a37116c6d645158a2a148469e4515889a35221e4c3c90a4234ea1e4c44d1a8d0f1e1e385211a6d0f1e2268d4287530ea41e3832d18d50f1e2938c788753148c64343a387460ea41968c688753149c63b43a38a4632121cec39d07460cb463343a38a4e31d21cec52319050e561ca839d065a31921cec52718e50e562918c8086530ca41ca855b18610e562948c3e87030f241c0855b185d0e062948c3c86f30f1c1bc855b18590de62948c3a86bf0ea41af855b18550d7e2948c3886b70d6c1d1833316860e521adc13716dd0d661ac839d07020de45a04359826e2db219ec35f0a2a146c1ad833d06b214aa284c57312c113d66cf83b71b410c4e438831312bd13c631d863f0c8218f427a86d705aa11ac3a584f10a110f4e4b6840307a515566818d0504e61552336c0010e0a1b7435e453f92c61a7c2a3451192d2100c29f407780021442033c2f7012201dc033407b85ee01ec033427992da09e41ea433b800a))) (q (ReplayFast.packedGroup 6 0xd464b483b506a22724504437792ba2bb41bb435387ae237a052c34d014a0d4a507c57b120e174450785d492a31e243c582a4840f1e2c261849a83a709ac0e9820712a1289607280e706c20f5a2accbfb0ab22f5c5ef423583a608d21b6c36d12ed19565f5865517d9288e37c8a218122024c1514a1f9a1e360450ecd1f1ae20f2450dc9a71abd28660fb8618942b01f44e3414f8266053a47bc68511ee1762506c969076a0d32504c969076a0d4a1b7c36f11b225a206bc5050a060a9206ac0d51342035a284c9670a121622501c1f90c31271e15689c7055527fe382889485ff0bfc4bc49fb8d3618b24fcc07d055901be037895c829f0e840a749f791e627ce00182d093bf277c4b149ed80060b1c168414f8072053a4f3c1150699279604383228dbf1b7c32948e390be11fa283c50711c602f24f1c10d1099061e38087a08307060c0c380c693bb27744b149e18a0e238c05f49df8d321c2a471c4ff11c625724eec6990e391a1e4ae8687006a02e24ebc50102a50436340868702a1040e0868133020514062848966806f275c01b80a305a1025e04b850112bd276e2ab8cba847b1ca442b823d05a9276627c885293af257c070807501b506065cc8b9b0302062416849d3861e271603e82a6810b053c04281509387257c21589f10a6927062c38585064526ce23a842a936303940738976919709840fa878c912f02ac16842f385ca0bcc37e84a686ef0c9c1bb84231601225643384ff1055149e17e82d4810325a41a683550102225227ac9010eb223721bfc96709ea35cc378899b112d0cf64c48b8712ba0cf45768527091a26041bf489b89ea232c6a58cc119a632ec44d49af89ea225a26dc4f509b51b9646586e4878f352c46583c68a3713d428d444d91961132348c9890d21148e4668522865b26244668987065a329a1cec8cd07390e8e46683a28d6f233435b435b93120d6a199c989066504de4c38989026d0cc64c48330874f261c4668989074e33ca1afc989119a261c1af4675930e262446686748b0326244c38580896726244c384b28a27261c46689890a250e564c38989119a0e5466649ad930e262429344cd9312261c26649ab9312261c1bf425d9312261c12e43779312261c1bb43279312261c193439b9312261c1cd8be08d5b002c35646ab80161aaa341c989119a261c34146f389ea1bca22dc4f508b514ae27a852a8a4313d429046e99a961ba2373cd4b0dcd0f2646583c88a2b232c69285149353352c6a749a79a9635424d2c95d01c600d405f49a3822e040a137c2a304de267e0fa82a68aa315444b1465997822f2a32ac6590caa0b52484c9610be618fc12b4429921211720fcc1f9085102f605e898b0175238636e88e08c1f184450a860e84b332c412c8cb2933b25ac1de813b08b90b2623a89070e8d0b0616082c912ed01be03789609283259466d84571281266e6c08d83096235a46b649999af223cc6bd499790be20da4cac703107a20b24c9c253131f32946448c908c5f18bc508862c931b1a6c30083ca8dff1bec37f82a48bf317e44b046a391b20dc44b4400b93121a8c0058173170d002e1ad800a93132cec4b38509167913d627a896a930f0cf44ae48cb919625724c2cddd06e9260e27c84bf093526062ca8b7492ff25a40fb83b3069925f64b284a90ffe139a0ccc199032e14b2479c8f311e20b5202bc74d09c2101a02ac05500ae02fa4bdc07f098a0aaa4bac31310c60ac241fc83f12cd25ce0f682b70c31108e58c80e9162d08a611484228487259c3648729048616224b8c2e505c125be4b3856f0d8612d227ec4f909fa0a92463c8c712c90116022895892b70a3c14980ba92b300bc015495792ce0b543d786c904861ca2444c4bb11111e964b0863d0f49254e4b0863d0ade13ca47dc8fb12cd25460f881ce806700cc01541d783ae1742114c2290c41150e2a1854112f12276203889d05a9226e6688ce919f6226a4a7c40705aa1b24394494d80ca055a4a5c4a90a1d2316462872892930edc3a5425584aa0b424a1c40507c92506671893f99ee342a49ec9610c26280c30a4489880e142c24443cb897e18b2193caed064d0cf61e5803b067924ae6488ca4808302ec05b805700820b42494cd7911e635ea0b9cb9902e62e6a490cd03059a341248fc40f03ee0a9c4ec82b29233356c6b6412b865e16140954917973217bc5cd491597862f2a489c5790c6a077c2eb4911837a0b52472c0dd01460f5a471c0e312bd12ae68184ab1a09131e24081c7098d2386360865291bf01cc04748dd8e96286c3a648db88d61d2a467cb990bce2e6a466cc4f087e3142465cd270e6e34a2464cbeb0caa2fb2095c12b0bad226e371872b0dca347c37383c91135229631d88a4918f1b1c394823d090123164f38726915f11d44af48ab8ade235c2c448398c7a20e20f9c1f3053225e2453c06f016d03ce58c8b1701e603dc16841dd83ba13ca452c64112f1228e67d8d0e91430ecc1c84047808e1e020a1c143024e14ba44fc40705aa1b543a8489d8d921c9244dc6eb1aa2225c6af88999ae23602195c32b05a1225e379852108661a341be8447074922561b082d0912718fc16a489197962f7a3c7c78f12d5223e3918a150e492236251849a911711d423f48898c7e18ca443c4a90f55221631f84bd0c6521de4af886b12be) (q (ReplayFast.packedGroup 6 0x3342568cab317752b3e5598bb8959b099c66949e98dae1f444f4874c959711c43a344e982da001a209c4e9082610b2564c03d0055224e4b683e3137a0f6a1cac63d11250d7e559826715360d7c33b868907292b1e1b782fb11e529962078a64958b11d40dd84ec88c7118c228466f8cde0de2561c86714d52b0626b86cd0bb92afe0fa82aa957b257c43389b2957712fc3834ab9837629fa55bc6cd15291a263448c9c956b2ad44b48dc51276371a55acdc50822371a355cab317761aaa0bbcbe50ab105d60ba8177018d07760f381dc95672ebc2fc8bb0956325ac1d0878e955f07bc1514aad943635c2383c7050e0e0a921f9c3f3090123564b388d50bb9201609a8804955719c42914aa9835e02da553c679078d2a9648386d70e0e11cc3a64aa38dae1d32550c11f0e992a7e4ae806d05de02f254eca9b12be2c0c211825c871723ec1c54653854a2544329437786ee2a6e56a809715ad2a6623a886b0ea5132e433875286b326a4654434b86960d642654a978bf617f4152461192ca139c5138610952b259441e848095270e841c549e792d207dc4f3498980ea2622293c2c70ff2149a548c03b00721c9a547c95d01c629ea4e2c40f1389274e0fb840f13a52a3615d80750ccd2a2e03e88b893a30de45fa8c0893130b34333498784c20a8a466c263089922e615389d1055114760f185d0889b10544b982ad00ea0b421c0c9a7089a262446689870a3a34721bcc9a706f10ca64d386af17ca0ca45fc86b7181a1af41c0845313521b3c65486e5197e1bac66988b9135d148e4d385229513269c1c046b5934e1ad2543c9a706510d7e4d3835e8ceb269c33a4395934e0e52542c1f708712a0e12f82a705560c1406345278a4e0b424a4c3b312911bc60f581ce8c530ab4155831303f21d42312c6250c5214ca2bacd6712d229546b8837f0de2356c4d78d57096236020e1c5750386076c2ed4a8192d207dc2888083069929fe43384ec86370fb418d4a7d83f207d40f782c912d129ee4ae80350df126164b185a70a7d125e38184968457177c11581e705a9016e158805b054d24566718cfd0dc61b9437586f308662614223868d0a4236046b88a1b1496343c395856319dd1e5e5fc85590aca24523cac1c70f2e1e5411e436f86de1a8c1684a798af6178c2eb464d8f3228a43264a438e0e290a53bc6990bfe0a942bf863694eb2f3419e4a7388ea1a7c2704a719aaa356a537c96b0742204a4fbc6a313ed21de43b86a712bd1e663cc87970b1129b638384730e8d19363cc8797096918864b4862114521932535c83d0dfa129a243c5f312c61a644ee8a01090d095635385850c71030e6588cb301860952450c96b114226d42424a69907a298a4fbc36f13ed299e041835494cb25a408c8a0c94c7217c22c49e592d204444f24a618cfa1a542e244cf9962133c6594a5f92d20f0420c4a5d80fa0c1c1534631925e190431849a7982e06bc60a4331934e0cc44dd8b8e86630cc45d349bb97322e6c4dd8b8684cf332466382670f0e259252dc9670ae21b3452cc589145212d252bc81312c50b8e2a2854b05a90b8617082e905c625da4dfc1f903e21d1a20cc969080a106240ac70308a1193e2e288150a61011609a80448bbf259c3278a170bbd13ee03f81f90fa60c3c15344f789ee13ec152417182e205b44bb48b999ce360467d8d711a1e292c50d48b596ea156c5d18ba502e62e1c28f4849926a174a0bdc47502f51f8e6858d0d0ac633bc33c44358fc610d20bdc6a7065d05de0bb817b08291e9e34d83688d67247431346af8d661abc5f58bed17c626fc5eb4297896a0a5c2f0477799621ddc65946978f3e102c20380fb0afa18d445c88b5084916964af86970b491ba620488488dcf1e9c4b045158a2a1ba21cec5150dcd0de61bc839c86b70d6c5d349a786622ea2374c9a70dd129564d38d60875311346838d1c87470e8c46683a9193529361d18c9693530e8c64a444d889a26a21e4cd21079117a622b8965095617b42f48554835f06bc4ae4a418e6229321a9c10914810416010835282070414081404581260112470c6fb11c111ee23d896a94a7121c4b147678ece258a3a1c5fd09461d0a336c7830cd91e6e43c879a80630844018453d92d2101429e412f808604ba4ecc20d11950db63c589d886cf35e46bd836706d9183e307896492ab17dc24e84b7093520c6418896282f31e0c0bc434b80de0d2a0f0c43f12aa07822adc6910ab5294613082b28d1f1a3c4ae4a3f8bee28fa527c6cd124e1eaa526c709107a20ca525cd1f0791292623a85ce948329044b34a478afe17d44924a458d3213b2521c47309d929063ce856f0c9d24962b581c28bb324942ec44e592c213942d64a3f8946081a184c30905c1025e04b895c9323257c06d899101b91b9637286e6825f024c0978958947b09744d5848d02e62e1a51dc83d12c928e66858a379352346c2264a3591d235ea2afc83d0abd17fe30085ff054928ce010801f01e625724cdc9671aaa356c6b986f10de610cc4c284470d1a266c2904a31945e0d0c41e8a2c939f098c66c46899962273c65943c78d120f1a517c78704c62592516c26312c91256381849493ab25b41ed89d507c128ae43384750e9528464af88670a59281e31989c9940e18c205ec0bd12b9139650884e491bf2f5c2b28bdf17e9) (ReplayFast.packedGroup 6 0x1b3c59340f9963203e458b4b31934e342c5988d8096e3100c3314b27994a2b4458a8cfb164d2dbe4b08bc10aca2c125b6cd550d152dae15e82ac96d332244f74b6796a233ea5aec41f16b915de05f80b90df201bc2bb4b6590be29aa06ec07901b92d8e4b489390dc218821eec08507b92d8615682af127607e43104b5f92ba0a3c14983e9136202f25aec17901ad2d6e67e8d0e96b307e42504185973206145cd49ef8a52155c58a461b907a2a544f7861a96372c6c5cc4acd9af227dc6bd45e79732179c5cd499b94aa266a35ac56f0acd0e8e35a83a2950f2a1c1d146b78d6a1ada219ca870d6d0e66219839886fb10cc1be46bf959a1afa5a8cacd19d12b465668ce686b70d6c568433186622b42544cc0f15112b3e5d28ace8823104449d89688f4f1e9c4b144df927a137a314c9c70c511df65a889628d8f1b1c4b245478a8e258a1afc35f12c51cbe3be872e94cb29944b44ac191f62b02326c64d12cd112e1d088fb089610da1a9c10b06a5141e283895c820b007c08242238e12088a4c1c785130517d643d85f4890f121c4b14a9b9536250201fc03501c605bc01f805c96af19f42164a7992be21ac23a8a9914e6265e0dd84068c0320f44cb44318c02130c34c84308b071a5453c446988d210aa232c58313f511462328450800b2c6458b800501e527ee26289fa911b130c4464b5598020de24c5c9390d32262a5a9c9330d412d4634c85f306d12d3e5fa866e969b1d6c236875296971b3c67d86e51a1e292c44ccd6712d2259c6aa84b111312d26246855c968f217c5364b4588de173a583ca4b160d2d0e49c84c50d4e262e2c2862e927f24fc1e44165951e10520aac16702ca033201ec03d05a1054e0aa898b02a522d645a8ace95a732f45694b4180de02f259fc56517e92cf603f8666967707b430c4b39880e28aa076cb1901da2c5a334c48d0cd22e6a589cb19162e2c4c0794b37861e2c7a363c6c70ff22a5201bc95f00fa1eb423b82a7006e07e417e84070e991e9e27b87a6966b038c0b7805c8e8712fc3a1441d883a1322599c79f10720b520b1c93b12da09c4331412982c604a42e8467185fa030a334cb750cd1148e3388522800b00141714ae781aa257a3d6cae712bd13ae3d684ea81ab01f40da80d4816f013c05b45478d36151a492ca551ae119c63bb86708beb17d44924b319ae20f2450d49db93b62b4a597c02f12b92cb66528b1496170c1c58542c385862cae165897695f332742ab8af896530bf41684669891a0e043348b98964f343c6718a4b19ee145451c837e964b3034544436f9af20dbc6bd4527859a149a591c7790545267e20182a307a2267a590cba3159d2c7e13b8b0a963b01d416682a8963710f45cd49838946260a58accbb15a52c4e17e82e2868720f406b834296230cfc3ce4b0f8a3e1232586c03b00721c824c1c5f713050cd62fb8334961701e415348d78afa235c2b7863d0acd2bde677825911aa32fc3678acd0dca339c3758cfb15ed2c262468bcc960f145451b857494931a7c5244777891a15ca3b9ccb119661ddc3b989788b17340c68289210a4d111e2c584468fff324c65245278ffe149a582c57315552bfe67b8afd99762b4c6714afb97322e6c0c082fb0bcd1aae5ba833306622b441bb88b5159e2f440bb8c0d151226a465486ab0d5e2a1c35b86bd08a633bc194889b12422444652818119220e6c4e84af9994a226a57bca1f134d08a6114896895eb33dc51c437998120de2579c48d179a2f7a44bc2b100b6225a578c1ef054d2bbe5ba8d0b0fc624844888677030219cc266c4cd0a4522663758a1b1132269a575cd79158e35ea574c2750ef12a6e6728cf70fc62a6c68549258b0624924c8c075132100c6021809300612b5627b82a508e20c7a26fc6150c2606bc56a441389be104a53aca750545034e4af80d901a60352573c07d01a9034e06989b0902b119440a4ae589821d0a1afc69f0aa2284c1bd42538cea0d7c33b825319111b063398676843b1b0436f420b843a082c240460f8fbe183a571c0d512bd14664b089270a312b865f5864317d91a8635085d295bf09c417387f287ab09c41ea4add8d9a139a56dc281051e224a4f6cb87135a27b2397c6c50e5d244e49082d11223340c1638d048453244c28b8229122218b24f6c48d13020e02436c86d0ba523566818d05124227b425546cb92ce1b2c46a45e78bce17bc16a41d783be075a4f4c9e905a92b260168ac895b319d433b4ad79a060b0c6824ad58a02055255ac4bf08812ace23985ce9537115c66c47618c7e18f4452876105a929d61e880768d1b1a342234a718db610e2025c4770095245655a89148aeb2ad42ba437f956a29541bf8a70947b2acc54d8a7487032acc54d8a3c84cf099c5598a9b07010ca61338ab50651266e55a899a935f2ad41bf489b84ce2ad444d433d95362acc19e49a7956a26ba33bc2670ced0cb65598a9b134e0cb235fc2670d7d114e1338452826f2a6c09b43a784ce2a6c55989a7074d19d654d8ab30ce9160654d8ab30b0112ce54d8ab30965144e1338ab31536269c28949ad953626b2266ca9b156613324d5ca9b156626aa12eca9b04b90c9e54d8326891b2acc246439b95662a6c1cd46ad95661ab2005cab300162ef45ea468384ce2acc54d89a70d0510ce55a8432888f2ad42234ad384ce)))) (q (q (ReplayFast.packedGroup 6 0x101c06e820a85870f444cf8067831e019a154c49911aa343c5258a1b0dda269c6c08d711ad20d2458e89f3095906a60d789a481a725ac1d98c9d009e257441e86fd12c629ac433895f18022dd41998331170e2e3c58183270a3e2b3c5e8842312c2215451e8be50ab22c9419e83b707560ec449380571782157459f8379149a32a403e840506261b3430d8499109e1edc5768cd91b12345c2ab84071522037413b82e907060f740d581ad05860aa40fc83490e9a35a423b80d3035209dc4af8c0108462c0c1d98c9d1b660d145ba833306622e3c193851f159e2f445f2855900161abc59283a30d7a114c0c681031aaa1aac57b8c88868b0fbc64486ab1aa90ba61c482810f750376203886712be0c4c37e87cb138a1b1c0fc82d500f311b43a6405792c2249c4b583b30dfa20f436683b710be258c4438b9f00f225ac4ae804f12c62d941d883ab012a015c134889307da2d7a02bc04f12ba25ac4b18b65012a217c4b086fd0d9a186c02b87b904e22ba4322876f08ee04d44ac407992be2b9423a8a730c8a1b6c40d405785ba2104257404f92d60edc4b0804f12c60e944b089630be61a64493883d12d60edc1d986fd0e8625ac201804f04e20ec41d5895d012a015c5bd83e280af013c4b583b70d9a258449389630d3217cc1d98aef060e100c13886fd07620eac4ae861b109e0d1409a89b502660e1452b8ae90fe60a8c174807916160ab40fc82cb00ae26c423b847501b90d1641e896110aa01bc493884f0d9a186c027896b076e258c34c85f307662bbc183895d012a09c437e834505ae02f4071841d164e101a20ec09512c2249c54888a71726082c0d7881916550d16493884f0fe21b3430d86fd107a2b7c1c488fb0896231c42b8b0d047a147408f8345072a15e423a8461083a18da3a1c95f09fe11d44338a2b0376291441b84070cbe254a1d2c969083e1d0c1db8b6104e21b3441e892712d2161420f83070f36134c1d287f08e87257c3a18b9702f20a925b0c9690b0a24e44c587d30c410a8649386cd0f5601bc5bd80bd05420ae44d84b3d835a0c6a593c579164d2cae40b861e84170ecc4a4843908da082c16a4b278eb6142c2938b3d0c6d2bbe37e883d10be2e84095c5790c7a2dfa027c96b076e20f44b0804f12c604ac4b4841f0b0a249c3668aef04c61e6c53584d306260e92577c961009e25a44b1841f12d60edc3f8879b09a50e9625180610f5601fc15e8b60825704ac1d284a68683129447d83a1115608f2027c96112ba25ac1db804f06820d241a3879b12c6107c5358b650626134c3f8806100fe22e256bc42d0871013e1d986fd124e1b341db8135136a04cc1c28a5712c61a642f98a6b16ca193c1898867035e257c20183d115d20a8c5108079163e199c0fc866307c6013c14689a50c36213c293846d00ad0d066b4896b0766155c64e83b1075625842b28bd716ea0ccc1988bc1179e2f8c5fc800b0d6225745c38b8f12c629ac5b28d890626219c4af8b0308060c9c28f8acf1796237c54483a30d7a2b5c1d98b65080629ac433895f19de0edc37e8d890d32155c64e8d170aca20f436688fb07421ca46448d550eaa1ccc4d48ca9197e1afc28e826312e62bec24685730cde32446528db307c6226c14683411af12b5e1c48ad704c625cc5468181091a15cc3378a4d195232fc35f83b316ca115c67786cf0aae32fc5e08b7514d6219c58183270a3e257c1898263151a100c4b98181091a15cc2118d89193a345c4b0856518022aac6498ca5162a2d4467d8d0f1496145457686750cee2a6c51b8db306fd2b5e2ab856516ea0ccc1988bcf17c62fe400586b115120e8c35e8a6b10ce257c2118b0316ca33bc41e86cd19b2186c42a8453067a01bc2b9866f149a32a465f8ad119f61b8c5778c89046206ac0d68c011556324c5938d0315ae2caa593ccd91a2e36cc5934aef95da3364535886712be108c5818b6519de155c68b8565170e32446528b1519c61cac67b8a4b15de145451b8db306fd2e8e6528d55113508c6118822f0aa50d061a086188a3b20f4366861b10aa1e542b785790a3a1e625d0cb9f110f1f7c4434b9f880e227c23688dc973b107c1524b978d3216a4237832e90d3251c434884893eb27d431b4b89805e154a0c3c7a3030e0a924fbc39d171104ae381812b12d11eee47d8728843b21e410e47b79af235ec1a08b1d13ed15ee4b483f10f6e1eec2bd49f988a62b445a5449788621e8a095c4310f4625a43808431092e1a642c28939103604aa3e5c40913f112d615287a30ad612d20aac4d713a905460ae881b17220542059c6e110be107c3e540ad82ba054405680b302a92e562ae8b3e9727254c3d281af00de154a269c81b09a60a925c8c1af171515ee2bd862087f706341fd47cb94da0a92362c18f07f5134e2398699065d03764af809101b90e964b4898b127216143e58620850f141428180d70f461b1436f428187420e24269813507a21de4151422985020a1c156412b825608a21bec37d07492e364b4858516c52e2e4b185f30d3214c25c4c3c911312aee4af8abb14212e165b98cfa970715bc20984f2970306ac37c4b7f8c6e27d443a4b199922179646f837885c72c641718b168bc7178c2f2897896fb0d1c3314b7b87da2d7a5bcc3270a3d2dde6548b73997e2b425b8c27116e12c9e6548cbf0d7e) (q (ReplayFast.packedGroup 6 0x13e4b0892712ba25ac01b83bd0dfa0ed44b4883d0d9a0edc04d89630be604341de8c9d0aae015c644856516ea0ccc198800b17ae1ac45e08bcf17c62fe435b86bd02e60edc41e83b50dfa1b344b4892712c60ddc2ad8b211796237c54489a9195232fc35f85f3009e09c46778d8907760ebc0988095060e077c1c182d718020de46488ca5162a2d4467d86e30e5607a42f98927107a213c254863f16f62cf452784df07c606fc0ad815912760fe431989b10d3603320f4c1e909fe219c34d883710d22514105875b0eaa101c5998953125e2d5a105ca9108162e4c23587d083d3108c5768db316ea2c0c1c08573155619cc33b8a9b0792145444c41df8dfa25c4427804a821b257c27f88670d3620dc3cf8869128a012c16b82df01b21e944a98839035e19f4497810d114d06c6433869b0f3e03620d6c4ff0915040e49386fd107a1b3442784a9110e040c527895f039606fc0e684ff10ce14cc30a865b106d04362168a9081b3101c06c87d0809704c41c4804b11f622ac20340d988d6102a04dc96b076e00dc1de83b512c2013c677856516ea0ccc198800b17ae1ac4493895d1b1225a4258879b0aae359c64e81730262345c5e08bcf17c62fe44b18a6b1b66219c4af8b0308460c9c2ad8b211796237c54483a30d7a2bb41c085730cde29346548cbf0d7e026c1c180d918022aac6498ca5162a2d4467d86e30e56292c28a8575146e2a6c33b8673191200e40ae8151021a275c25184e481b32d744b4409b99de36245588c8919222e8a04ccd0b0791013e49386fd12d220f4366885f0dc2221c027407b91ea23442ee4057841e2ac2027cb630ea215f4203404b82620e2455887ba806f20f44b583b712ba013c025896912c2249c02b8963006e25ac4ae804f00ae273403d8269060625c404d85490edd01ee4b58961009625a44ae804f00ae249c41e86cd0c361fc442a884f04e201bc06c8077026a04cc04c82a3031e01ea01bc6fd16ba00dc0d689690f36249c41e86cd0166217c251806108fe1eac236857a835b040c4af869f1456219c23a875b03761f4441b81a30ade075c32f866b09e500de3cd86fd083e1fc4427881b054a02cc40a8473035210241388a7309c2257c19c8095060e00da081c40904d20b9418387f30f96210408141a392be1a7c4338ab882070a341f240dd812a0c2206dc69f1689015e4b0896b009625a4027883d076e015c06e896b12c2012c4b4804f035a03744b5895d009e012c4b089cd07720eb44b48103026a04cc4b183cd083e036c4498adb07da257c1f489b1051a0a4c5af8a21039e08e4123824503d20c744bb81ab0362154c5718035027e01cc0d182d082071b3441e8927110e25a425288fb0742258c20f8adb02060d0424a87bd00c1040e20f80db12be1b3449388ab107a221c527806f0946125410e84a7050e215c5868729105a206c16a879d0aa625143b68243035e182c301864f0d2a040c1fa41ad84c615240d681350edd06b61318409124e20f436684a511f60e844b1841f035a249c41e86cd0952128c24a885710961e8c176876e835b1eac15e8a15138e257c03f84ff0d3e018424a8341094e1c840e589750a6e07e408f818680af1bf43cd805712c6129c20f83430626219c204895f035a098c3e5828d07c506b64b48b5d083e1e6c49387f1109e206c1528473102a06a42b784e1141e196c33281df0c2d06a62038aa505a9068e0d18006820724b435940dd92d6013c0258961124e25a441e86cd0c361fc442a884f01b204d409983d100ee1dba06cc927107a1b341a080d90ad6125206dc83d15ca218c24a84a681b3129447d864c81a7293465440919a1a0f2202bcb6512c5013633884ce8097013c4ae883d12d60edc1d986fd12c2249c02b8963009617cc026809105ca09c418387f30f96210414689428123257c27f869f145611d443388370eaa1d6c0dd84ed128e251416a865f1705013641e86fd12c609c42f98927080a0ec41d586cd076e186c42a884f00de037408482fd0ade01341388095060e01f43e580a30596149c1eb89a5017a06ac16b82e0809b257c27f869f08ea219c539883703ae197c279404b92d620f44ae804f12c6015c4b0840507620eac535831310ce257c03e804b04c608a445c87cb03ea0a3415e83e5031a288415081ad073e0c6a025c04f00ae25ac41e895d12c629ac433895f00fa0c4c4b0885500de012c09a81330585012e66c896b0766155c64e804f12ba258c535886712be30045ba833306622e1c5c78b03064e147c5678bd10846258451e8be50ab22c9419e83b7124e015c5e0855d167e0de45268ca9197e2b4400586af07461af42298cef19f61b8c202884f06261b3430d87b715da1fc403e8d891a2e012c0498091133e0be40c686991b66040c6aa86e50552232446784b31556324c652889b1ad21e6c40d82a508e61382025c96b0766013c4ae883d12c629ac433895f12c221541db892700ae01bc03e840506261b3430d84990fe2034c17e83d701b202f406d84770672138440d80010416009c1178223044e013402585f30352254a105c057009e25ac4b0883d12ba1bf44b18a6b0626219c4af86cd0c36215403783b701a604242b7807d080a126417e83d701b60ce406c847703ae082c13b8389050223ec28e420b8be61f2c30b81a90a4d03761d986fd076e) (ReplayFast.packedGroup 6 0x130c2c282070c0e18e2082c105034a069c4bb490b92c619f4349861e91ab23544b148e98d3618ba46ac81b0a7d0fce29283f28e432344474896907660d52147c643020902d6147829301690c96390876b06491e5e5e58be50f2d01d600f801900ea105415642bb92d2241c5c6426184c207d430c408f857601d4070808e9193103c1594897912e12821cdc3770d222e3c5908bcd07362cfc4b048c792d207d4532488b9b021fc629087f081bb0b9406e45fd8bfa126a117c5ab08b907764b3896103ba08ba439c96b076a1632235c95f0f3a1604235842a85cf327452682e6841712cc105484992be03844c8481f99de2be2408c95f1606108c4d646478c8e03ea121cc8904851fc622d868d06f91efe4b287850fe11eee36e87a08f6f0ab418987468f5b1d64480874c8f4f2db46bf46718ce2259a3a1c40303ee2cdc2cc4721914a1db419246018dfa1802363c77b16c900ae049802a8d6f114c36746ab83720d8a354c1310e9205a234ac0450545079e0f389f510e5146625185188cef1dec48d87dd156d19d6384883d094d19c6493896711f2296a29ac53513fa14ba337c96902322822334ca3715fe342a332c313094d193e3bd88868c9b140c51f44df90c613fc2cb413b8276137a325c96908062a02272c95f009206d427246338d26171230bcd890a41185612886fd0eba1ca2307ca351af1182e2828503030d180e1ff89768ba725a4201897e8b0323444698b108af704c45494559924e12d229bc29105060f6a299c83d092a20ca1a7c3a1069d147634d833689cf25a420189e689cb257c18787ac89bf04e4151446797822f2c5ca896088cb2fd4544444f90361df2221c64b1416110a20ec4670e99012e025896a87cb24e4232437593522dda173cca919de1072056c15f0159054601c82e70171040e3498634809725b4174810312c6054447d83a107060dd44ae896112ce0ed44b486cd124e22ac3c383bd076e258449386cd0be6289c410881f102206c4394804b12be0c1c3ac84a90ada02544b8867d0d0a139c1f2858e86eb25840a8896702060ed44b483a10d9a23ec49388ab1b1236cc1db8963077a345c4ae81b115da0dd21f2c69d109105464b1810312da0ba44ae87850f0625844b383b512d2107c5ae881b02a2113c06f41b18dfa17cc0d843758aae32744b0856517ae2dd4199833117822f3c5f18bf900161ac464486b70d7a05cc1bb855b16422f2c46f8a89135232a465f86bf12be2c0c211838118020dd41bc8c93171a0f920a8c3b512d226dc5ae8150889f00ec22743b7876e25aa24cc95d15da2a72245ccbf0d7d1206555856512c111864b085810aca2aaa20ecc890aae324465f86bf15f10f966778c8907ca27bc5b386d287cb32244f7824316a22a6c67d872b160d0e9647d83a105531b3439041038552040c4b4890b12c625843c2878312d2134c20f896686ff208c4108368848732742ab86c08207258c08185f312c1068e34c895f09fe11d426e8abb0345062634c81af172228042e2410382060ecc4b5410385521dec4b182a90d32243c081895f0f061e14121881b14e5040e4b385570d9a040c154896d12c625842b28bd716ea0ccc1988bc1179e2f8c5fc8c01164a36244b58403193a1e1c34c890f170e2e3c3c1878510360f8c1bb83e50a3e257457680df159e108c2bf841f1796106c2eb88df08da11d41bc8b03149a26ac1ba8c93074a329458a8cef195232fc5a88cfb0e562dd41998331179e2f8c5fc800b0d622c941d186bd0d7e1b8c6b48db3170e292c28a837f146e2a6c33b867517320624575889b1aa90e9668b8247841e2b7a081c103076625aa081c90f12c6040c4af82470552258c2d485a701bd091e5398246820725ac154896d0f0e040c2fc84030cc5040e15489630d32243c4b083a50efe040a1d2c967055225b43c3840307c610746d98c8912c62dd43668557193a30044b08bc106662e1c5c783770a3e2b3c5e588df06f232446528b150d32243c4ae8aed1b12108c1f280df08c233bc4b0856517ae0ccc1988bc1179e2f8c5fc8b25135232a465f8b5119f61cac00586b108661af435f86e31496145434c8b870afe106c1bf8475146e2c0c54d89ab0749040e08187c90f8e11e437f44619a2e208c410877c87cb289c26b870b101a29b452183e51405107615489630b52169c06f40c381860bec26743f188ea13743d341038f7e1f243e287c702061d421f2c28d12f90f760ff87468207142c4e4810287730de41d6cbcb11bd0e961ba86c087330fc42f685248257218449b86a90ba5040e095810285530aa44b6437597ae2dba1a2c8af14210d061078a6e863712ec31b430992be2c0433442f987320dd2174c03712cd0b866d9889a85971bac67189a719fa287a154c03712cd0a862fc866285031a1c1684079880e01e2123c95f0d3e090a122c39d19ee1bac59842438dfa257c27f8867145611d44cb42398d3217cc095422f8ade1622086c271021908a625f852c844f21ac445409b924e026a10ec6e110d60b22105c5650cdd07a623a81ba83bf0d4c203415b900a0e220acc1f90dc22972086c3070f95040e4428b9e813712a4307404f898e08f4240403792ba25ac01b86fd076a25a441e86cd12c2249c0278963013609c42f981030096087c110876e8137258c535831310ce257c0da81670f59))) (q (ReplayFast.packedGroup 6 0x61457589610aca244c25080cb01c2032407383d706c60202250c6f919b22eda1a8c48d0a3e2e1c1a886f9017e02e44b2806f108e2b0c3668a2f164e1ca430889610dce19f42c74351819603241b1836506a212840878a42810307b40404bb78cb20ca25dac86709fe257426286c713fa2c3e37c89648b67170c2d98b8717362c3a391c0df006d1586391856096ab2ad40d842b1976a2d5204ec09d014e0ac25dac76907592ece5c78b208453257c27b822905492ec606f8a6a975f300459245dd8bba259a53dc18f11be2d52233c46718020de252cc20d039d21be1db8a2688bf28fc3f9415984e205620eac1d503c6117a429c78b10a601bc0c88863035e21bc42386fd106d21be4ae89fd0175139e52c896681eb11d4437890d0849031e0638415035603d453d43c192da1da41ea418392d20f0427340cf819e03444cf405d83060172317c6a7098a18ba476cbe317f1239e47388ed12f12c164f68b04965b32742ab8b2c866f257c3538336975b1c2423e4bab97322e6c2f585f112f12ea64b387bf096927e664489a913f12e9e055897a974b2e944b549f799b633bc6448557192232fc6528ad113ed27e66aa8c9d0aae32a435e89f8974b0ef4104857a87b30f644b64b8d92da0f643c38b8c9747092412588b8974311244b2458192da100c224446992be1e742c08468833f10442c3819f13192e5e280875e9577257c34d8aba972b112433189650f0e29aa5c6c96b0cea12125c1c1410ea12dfe4b583b316fd2e064b5821709092dfe10b845c96ef0b541ca84bd0c71177e3d185de967b25b42028448940b0a9424a8b3c8bc31b2416a40c581a203145818b1707010f161e283628bbb177450285e096e323ec42549f9997e27e23f2c7e51a092dbe1db838e885f1bf42174a25876e289a4cdc20914dd14664b086810a310dae5258a370a2a266a1b2ca2506ca0dac4d84b6d80fe01f450bc95f0d3e13fc1a24723942e1c8a2c9c9910b260edc4838b6c96b31d3c2058b5896db07e43f6442b837610ac0be82d48c070ffc1fc860309a20bc2445cd710dda222a13fc74704fe1d3a137c40f04dd27fe0ff89fe8e0b0ecc1db841b10361c142134b6792be21ac28e48ff95221ca447d875e8a2325a41d985108687037c1a143d988060f62019c135042200ca0dec635037a18b23bac7750bda23fa4f4c79f107212244f44b6583621a6c41c4b6192d6166422e4443888625a21d6c96117820eb2329c2a50db6194a5afc57f0d322d5e1ca8676953f25740708a9e8fef249c32087f711d6189a2d0c5a100060caa15bc1ed056e0aaa5a9c8fb076e0e3a249c4110806124c3174b45910a101a59fc8fb09492cf64a881e69673100c1318972959308845644b31880e10e2472c2e511c92cae2858634825f08840974b2789ae0f8a588c70908f921ce47d88729617161c33b4b078b0e18da57cc06f04ad2bde6c48a891131236e3ad88da95df20f41544a8583f22a124f3c96b042e22824d3cce319fa1b8c37286eb13ce269a21ac4bd086a1f5a572ca3715bf115c6854ab9842e26e255bc82b106a025c42388e4954b07dc18782b29533161c08c862c952710442018620933b25ac10d899c951325ac1da838e937309a406e441788ea241c20b49ab841e15ea496c1b5009205a2472c95d07ae2394168460387f2180a37bc96903ee1bda446c18d031e1662171c11b0216108c171895e8433101c20541bf839606fc10c48698626092c212435b86b62e64198833316ea26e45cd43f387e6259201ec03d12bd082e1058960831306244b144b5896a259a143c77b050d0e6e4d5839a8f7726ac4964079821201e2323c96d04d2198a14fc29f0c8d1b7e43c87ba83cf21e436f41d983b2079a33ac2170ce918063bd860082a305444ae451d8a3a257a2bdc57b12d50d3e104834e85e30bc459e477f8efe2232352c6a510d11b16362896c80f701ec4b348ab9156259a1fdc3fb12d92a065b8896c8137026c4b2405780ae25aa533c90516a527d655b896493e706344d1444992da1124331437b86f6258a136c26d13e5023e036808e8cef27d431a407784ea01da29ac67712c9086629a895e808f0864023404584360112532c77f15c90cae1958d0294c3007400c81808047008c00f818094b7022c1a64a4590761672521c1ed07ad186e30d8964947f25ac110821f05ba1dba51eca6112c528d6216849f081527de67d8b1513ed289e4b5845d136a0e42509c4d70e3d23fe47f831693ef35544fb4a0f85fa16824fbccef0e5625044fb432b9a0a2484195468f81c21a3a505c4ff10ce02821bdc37b14260da2504c96b100a27224fec52d01d214e209cc96b02720e1a4f9c06b00cd240e34d890310d1148667e86e30dca1bac37982f90d1a14844f3cd811ae2286c52589e188ae343a28cc51912c1273600b801107a2102415349c991f60e224dbc4d71125269659085951169264637e8b389287166424247ed94ce0d323f2c7e50fda25e236fc6c30dbd24ee4838a98912f07e437082aa814725a44838620807b028c01e8896925b0e6c1bc491b8626217c156442790be109a487cd0d146d00b601689e0810b2574042890e89ab0f5c26a490f87ae1be2472c06d01791a562cc8694912f23944af460792ba024c017897713622e020b5c96902d605bc3a481ed112d069e42c882e834b) (q (ReplayFast.packedGroup 6 0x2ac2045c63d0ade239c2b3401d897612fc03f886708ea1bf44b1869f0bf228ac4c884250eaa142c3ac857903f22c4c00e80c91206022c2ed868503c628d449789e9137a225c1f182c709ae189a045c96309fe03245c5401d92d20ed42018ba706a9006e0068b01064e22d4233895d16ea006c00e80f307022bb2006c08b16060c9c45a8b7508ce00340b9848d0931029e5e08796801b259c0458b03064e22d4233800d12d2241c4b18b870d322dd428f895d12d612345308961030a008c5cd8b990bf2107c06782bb12d2241c0c5841504c6029c18883010c06032c1f140cf92ca05e43df84d281970fa41f68976814f16143e580cb00fe0ab405382ae81971e44249863f00ea10f2053c1f91525022e04580cb06ee22d414b896117822f2c53d895d12d61a540468599033a26f40068969061e01dc13a81ef0566029c0678b8700920ef412886fd0eba04f2067c863116a119c5ba851f127213142468a610046233c48b8afb082a124436c80cf12c904f6370893a819f1dec3eb40cb86ee22d41d68c0106f1022e006896906ee22d45e0896316ea0ccc198800b17a21abc3cb8baf074617e46c4813d137a25a4481886709fe161423a890712c21a7c065886709fe11d434f895d0c5624e44fe80cf1306259413183e3011607e450186e9050a0a2c06880bc819f13fc23a869f10ce18ac29c892f1206161448380cf019204fa065c0cb10ce13fc2c28475120e1a7c04580c90dae12fc12a8539072a04a40be86fd0785032e5c8853f0a62176c4a28db30cfa1bf410e8a2b059213c412a81590976032c5178263028a20ca065c17f12d21b5c16a82fd02b2345c0fc829519de251443384ff12c2280c374889301a2032c26b816509de259466c83730aaa27e20a3c9390bee06920a2c83d12c904fe4a285310156176c33e86fd07860a5412d8978827b258c48184ff0b0a11d448389610d3e17e437e8b6503622d54515892f01921d5c2ed85e3128a1a1433d40c988ea241c2d380c91035033e4c28475120e032446a409d852e267404e80150561032643386dd0e0e1d1a062c2a307a22bc2055c90702f502a636484e6813b25ac1de8b60811b0c3c03e81ef1399022e23a89070849016e0f586f1014e1862006c95d00b60034211896b026a04c44b185ab0d32289c0468b0308ea209404588b506ed022e60083790562022c06483ac811b0c9c45a8467067902061bb851e80b7003402d8b03064e22d4233815f12ba108c19e405b810200344b5813108ea258c34f8385136a295c20d8587076e29cc5c3813500e22dd42fc8377116a147c23382b1091a00540008b99122e04f409f896102f613741f884f7011a219c4ae83b704fa025402d837f104e20242628645137e27f436a81cf0df210fc428408d813a219c34f86fd011a28bc1e684a7107a2592046c4c510ce0edc0bd84750836161c3228a7f137e1b5431f81cf15f60f9c046409d819e100c1e881f515d20c8c02a80a90301023605483228103020445a8376810330041bc83ad001a25ac1d9888d136a0e42013c4c510d614e2006c00d06ed00964b583a11511003645a8467004e0034581895d08460cf2006c8b512c6119c5ba8027170e147c246891712c21a640c28b9b052e00342fc84ff004a0a64242402588ea219c4b5809d0e1228ac3a381f904262bec2f383950eba12ec0e0808107ce14e44ae854503960b3c1d88383004a0004046821f028a15fc2d789c1172202ac30c836d028e2114178803b018a0d820a3c96512ce249c14f41458d3217e42e786370b52169c40d819d1762081c15b8964804b2574433847512c613fc34c82970bf20ac451082ed044200940a2857f0b5e2ec45c88b0e828b173c2d38bb112ca2ce41b68704813b25ac433847509fe1a645cc8b9b0bd606144678b75013a251c4a28a2707120ec40a3814512ce1bf44c88a2b05f6257425d81c10eba10b40c089fd0a720c6448e81cb09a2031414f8964813b13fc34c85f90e1626144ae809d00a6025404980cf12a2137a04ec61f1736151c2d7886708ea1bf43a381f9013a109c42988d4813b100c4338475122e28ac3a3821315f6179c1ca8b390976259431b819b0141016e13d840303ea1de4183805b013a0602175c20d04220ac2167c5f907ce0d340648b06853f1b3430840c595da1be416782eb018a0c7214cc96b042a086c1584027916a009c14c40fb8eb21d5c14f848f01f50a661d68c0106f10a5e00780170561070e4b58a27043e0884158419b84e22972040c8c304a9009e45a846702e612344b1800d08f625ac1da8709111a1a644b08b750bf225745768a9d09fe28ac23a88670eae142c21281f90192161436e86a5117a230c31c84bb097e264440d88d503862e2c2ed829915aa076c2f187170e220a5a006c96118020de41db800d004e241c040808b019200cc46f8bc117950326202819b069902061588033916a0dda015c96b07420e32013c3b708b900361db800d004e1172006c95d005e00ac48387090126003c006896b008a00cc3988c9d15da2dd44ae842306ee22d423383811606258c27f85571a2e32246c4896b120227ac48685b30d320edc2fc8c0106d214c46d98945035e0e3c5a989671aaa0e7c5da8cef08060d442018d6915da2dd44ae842306ee22d4233838116060ccc1988bd100162e645308023122e) (ReplayFast.packedGroup 6 0x1af464880d308a632945b986cf162a33ec1a8872b07920e7450d827d146e0de468b422392da098c4e9807d12c2101443c887b01ae22f445d88b7145207d437e89cd04c20c4c15e87510eb2088c4a38945136e104c31383730cfa089612b84f3093a15bc14542238ea21d5c2cd86a10d0a19f41c884130d6501de45d88bf0bf2164c03e896d12c206340c788bd116e1e8c176859d07a2088c43c807d12da10144b588bd117622dc42f80b300ee0c3c552891f0fae1dec4b282891125088e4e985b283cb217c3c5882a83b725ac1d983b5068e25b445e88bf116e28a42d685af16fa11241f0896509ae1b343c38a81002209dc37e883d0e3e2a5403c84c703c2253c0ed87a30f7e25820f0c347089225b45be89650f0e25ac1d98a0911f200dc0f081e5044a088c17687a30f7e25820edc473086e048c2ea81db0f3116be4b583b312da22f445f88bb10f622dc43c8a290bf2258c2c989610b5e176c113895f12c221e405987bf0b89176e363885f0dfa03cc06b80b312ca01e43a8895109361d54419849d05aa098c38787130ade26dc2c445af92c625ac1d983b5068e25b445e88bf117621ec45b887914521bf403c85ae8b8b0de44ae4467860e22bc23345b385da29b4189899e8b5f1bf42fc83830d3218b431c8b6d12c21efc1ca850b04c60a54314430990be0c222d6c5b30bf216b42d7831306920d1c4b688bf1176217c433895f163e17144b6827502b517164e2862d0d32258a2d9c5ad12d60ed41a388bf116e11244b2896314de1a642e784730f4601844b045ad92c60d1c45d88bf12da25ac1da820d042216742248965116e21e434c85ad0f46206c55945af92d60d1c4b688bd117e22ec2d78709041a084432284730f46167422485ad12c916be45e896b076622dc53687a305ee258c4b0806112ca232c0ad45ad92c201844b1459d8bf21da42ce415b82b625aa2cec9630b271a64316415b8742056a2c7c6ff0f4115e648386e10ea515ce1da86a88acf2f7c232455d92ce03bc07f8961152e146407e822d0e45156e4338a7c816f014c05b4327864e2c8456789bb16f115561f38b8f159e072c5ba8b788a9f12bc584859516e915361e68b2483871ab40e143f1897e134c35783cd07e1072632881c9039a195c4bc849f0b39031e063895c826f0f9c09b454b99822b422a2ccc116a114fe66086be8a3f32fc5a840cb949a032a27cca4d195513c64d480ca89df26a4655435b86b62f3a26ec35b17a1002e1ad800a86630cc45e744d386622f4225fc33100150e061c0855c89670e042b944af87022f321bbc3770ab512861bb8690864f0c9c2ad417b82f625b20acc40902b1124e3838652892317ec5af439b928625aa105c39b04150d8e1b189648147028c4b443d587aa25b21bcc25f06f1123e347895c891b248c47b4481935625aa23cc409092501e6083807882ff0edc0bf409f813e2b22233c3b710d1117e37d86de88b317dc3bf43c588be30045e08bcb078a116419843c5878a2f4454381771649117e24388b506ed1166199848716e906b637e883d01be06b21eecc0106ee1a44198895f16060f0c21189a5078a2a1c2f98b2507ba0e044ee8b74887b254426f441b8e02079e3c481e681ab0c1c06a4417978222420e1c6af03850fc65928a868387070c54343e7864e1a421eecbd1179a05da1e6cbd70aca23b21e2c00b17a21aba1e1c95f1606108c09b43bf8d3211e21d6c5a70d3e105a1c9c4b3090102ee4ae873701750e46216897911fa1d4218ac1b9062a0f121c6c8c511fd03ee34e80fa870b19fc3f14383920e134a1bcc2e508bd0dce216849f0ea10db6384820f10650d8e4938adc86c3218c253435592ba008400f83d714450d466778940869b17145008530867b10e434c8b2a866f336c4b2867f15bd0cae4b089d713c5080e43c872f0406238218ecb830e8d0c2637e8b9e859f17cc34d879e858f2e645cd8a610bde2baa160c96d04e20f8a158c9610c2616b43428412855f28bc4b640a38b0a028a007c017001e0f02156cb1515a61a24339429f862a0efc1b141f192d207c452f429992be13e425f8344852f257c4318336852b1b2431187f9057a2592145c4070816241c23687d0820725ac0988a8881f703ec081842c84fb35546ad89ae84f7219c22c425b841e0e4a12ac70d0e2a1d2a128c5870b0a174a127c9670ad61fa2114c09706d1087668187f51a09084e4b582091141062e0c582c0840f286c44541eb8d3e251c499890510d906de0db836283c711d4353802683972e1c2ca8bb283871e5c59240af89a225dc1c780af02a506964ac895c82ff11dc127842482f71da425741658626219c571415f89ae27520a2c9ed0ae5004600b801107a504fe0468768827b283c19540f38dc2241c53640cf8fca340a065c6b90d761a24654408b8806233200dc9b312bd00364b0896b001a2c0419388b508ce2dd400d8b870a3e0c24576401d92be13fc4338abb112a0f74114401b826200345808327116a0274006895f16020c9c45a896309fe119c43b869f157a0d1400d895d16ea2bb41c08b170a9e152c2a680cb011628ec51984bb00fe11d4131801d120e25a420182b705a22c4c17e87550b25022e25d88670dfa258c27f80cf0dfa04c44b183b70b9224345a985b90386259c417894f128a022a067c01d145e09c441940cb85d6))))) (q (q (q (ReplayFast.packedGroup 6 0x342a057c173164101c60b98776807b1d2459d80178e920afc1628170802300444b0401392c20046008896d0026098c3df401392da00f42618403096e06440ca801700fe22f445b8a2907c6135c37e8012802321ec43c8071002211ea038c38312c5004600889650e12005c01e807f12da22f445d887b116e21e451480710806098c2c083e30bf2135c4b080af08061c2403f8191096e004a057c7a305da29b4239831310ca21643a682a703ea1da44b189df01ae145c422894502c21d82009c7a500f21b9c009407189862d1c3d140138c520a5416a4011802600f403f896b12da21ec43c8011042208344e5807108060f8c4b180d701de040c1c182f709862014151895d070e1dc41d88349029e0a9c15580c103560c0405880ae81df258c4b085f312c2249c4b1851903a501c601e807101de1e8c0c882af039903be4b6896b002208441e880ef10f621e44b1838312d60ed409c407192da01c4201896c80e3098c01e807f00e2246c14683e280e325ac008820d0422005c4b688bd116e29b43d182f70546112403889630aba0e1a008c709002e089401e807f12da22f445b883d024200442018263024a25b4131840302660a3448d8a6c826725b4131840307c500463848010824b01fc43d87a301be064c419891b051a0f8a090c77b10be29a43a38193024a1e8a008c017117a21ec45b8011055e037c1ec85f914da20344ef401192da1b34112883d002e00f44b588bd116e05543d182ed039a06841118011007a08944b681550f460bb40e681a1107a01fc090818d031e258c332899e82431e8c2fc8223044a005c45e88bb10f622dc43c812111f6040c1c189628243258414d8aef1072254c09089950cb6258a008c3d907a6004413b813303c20a6c577812104f61324455834a83c3089447d81e1071d088e4938960839b20f442a896082ab1efc4b04017802e073400b896512d6055410486cd044a20f410a87090766004c01e807f12da21ec0778223002e25940aa870912d6082411280ef0d9a00f443d877b053a25943bd888313ea258c3d88674853b2bbc09085330f62186c4b042238276100c18781f7100a0a9c1c78b3f055e0e9439481210e6a14ca0e6c7a30f7e25820aac96b0766289a00bc58112c217e40aa887910f6258c06b803d12da01fc0098017098612543d188bd117607320e9c9630ae21a042d185310c3a13ca0e6c9630986145c4ef881b128e251440a8325072a0cec3d884730af105560aa896d080a00f44b587c90f7a2284446858107c2135c4fa415592da25ac009803d00fe274c046801702760abc0aa880503a505564b6803d00fe004c00b8965027628a40c887a305da04fc0aa896b039a22820e9c96b090a22340aa871e839b1b340e6413b880607dc59b40db8056074c40240a98fba178c1cc401788060c3c0fb88b8802700f44b5896d117e22ec4af896300261e8c0c88197131a100c00b80a9111a160450983e08153005c4b583b3144d005e4af88bd10ce1bf4164401588060ada009c95f10ce257c00a896301de21e440d88b710f622f4130803d10f213f400b896d0e0622fc4b1896b00260bb445d80db08c604ec59f82230ed225844b189f10be618d42988b330c12181405442238b022e344b2401592be00f426288b7117e00f44af8963117a21ec1308223002a0bb4077887909fa01fc4b688bb1452100c1e883d30ede271c4b085f913e21a9431a881b0e06258c231854716662514192829484c303bc3838aca844722dc45e896b04460bb41518703144e0854565422592c625ac1128221043e09841e0896d150217e44b08271042e1c2401e807f117a22fc45d88b7145201e419e851706260e5428582950ccd0a6e2038aa1080e107444e426192d6089410f8221042e22f445b82dd168e05ec24b4225917a25b401e8225144e0d1c1a48a2700fe130c1388467054d08964b5896d007a01fc45e88b70f46289c1d9834706922d1c536831304e20a9a111c3b310ce29b20edc1f50781073610a8599100a268c59f8508838f189c3f587e705a907164b185a906bd00f64b18a1712c600f42c0896b07b20abc0e2896d08060f8426b871f13ea071c4b286cd150221e443d80d714622e54400827700221bf40ed8805071e23ec438850f115625820e2c03d03b622fc45b8581070e07144b285ab039a1e8c0308960836f0c440db41cd88e61a642e741c592d625b400883d9070e09dc09d40e7838a073430840858626217c04540778d9a20f4394403d8bf221e443d80d712da22f445f88bb116e164c202896100fa01dc030896504c600f442f878b09361f5c03781c712ba0af41798aa505360a7426b843f06f21bf4531830908721c4c455403d917622fc4b685f90b2601dc4b0806112ca088c2ce826313a6327459c8cef08ae336c5e08c01031a063c43c887b01ae36244b58db30aae098445b88bd117622fc2c9896d12c201844b2826313a61bf403c8b3900fa101443c887b01ae25ac5148947128a224c4db83e9010a0c4c433891b101a2a3415e849b093a2574510803d05fa0b54203833a810b098c4b08751082608940d7867d0d022cbc4ae842d1442189c40286f9010a0af407280e709a20c443e54225844a2582130c59b035e1a04597895d06aa2dd40068a2109420ddc0c08805010a0cc459083a10f2e070c6aa8c89175e) (q (ReplayFast.packedGroup 6 0x2ec21fcc6fd02f202841a1885910ca17642bc43ed9a2e33bc64e804b15da257425083c3015e134c1e68baf001a034c25f86af0746032c2ab848b12d604c46c489691ad210dc2d78c89192235546528b150a8a33ec371872b0dca292c1a782e19aaa345c67785570dfa257c6c4895d08ee20f43668871161a1ca43ae8b3515d60b821edc96519b6115c55343af908612321a7cdb306a228dc52a827c863b12e424e85fc814f134c0538bae863726642e3810e859735e46bd860f133223bc2a1428788a6121436886e5059509e6493869b1af235ec307899911de15b4444810f0a861984312425b84c610544e3410f8c7e0c6a066c95f1672033407083d7021e15ca0f8c1f10ed1093e4b5820908c5088e25789dd16e907261488722833f008c002416988ae36246d98bb681f30ed4098816880f70ed4111404b92d611b407c85c512d205e44ae804b00f61efc27e407b82f211dc03d84090c8d01ee0cf86fd02f220f43668927158611c450587930f0a100406f8a97128a251c03d856b0af20ac430981c90f39067e573831314d61e1427e412782621b344938b3f115604c441e86cd04f20d3c37e8b3f009d012e23685c512d203e40bc804b0f7e13f2025c5c501f2049c0cf8c9d12d236cc2ab84a1097e2f5c2b286b10962359c6aa867116ea05cc0a784d3079a06844af84990a32096c60083a30bca093c4ae813104c60b9404a83db0a6e11241f683e90526012c1ff80bd13620e5c2c6424f8d7a034c68b848b1b12207c22a8c92834305e4167847113061e7415287a3049d067e37e883d0d9a04c439c8ba5167e1ca2093c5c501f2049a0a0c11f0341049e4b486c710be067c0a0812703431b84366883d0dfa1c9c2a38480833f217c4b486e10d9a249c41e877b0c9a1bf4443879d0af20a1c0c381310c02047c4a2894708960c741c7416382620d3c37e8b3f15dd03e607c8965081211220afc409089104b62e0834c81f304b40b18d170b8a057c1de83bb075e0edc4b484b11aaa36cc4b28173193a17cc2b28cdb1ace25a457684a112ba11244ea841107f20fb45b280f917822c0c1e1833116420f3460083b91796096c1f88aab0bca032c64980d308a6362440f415f8b8a0aea096c46d0be625942e28969025a2dd434088f90ae210d2096c57d02be259422b8cef15da12840a784d3079a12fc2b28bd70d62058c68b8cdb0b8a25746d984491aaa2f045e58bdf08ca0e8c0d08411026217cc4b48471059e1a6c599879d0d9236241c3845d071e27e447d8b710a121e8c17b819f025a16620d0c95f1606108c2598c01169e2aac0658c9308a606843678cfb0dca343c5258d89113115f62e282ba886b098c1ed84d709ce254c42685e087732f5c259848716e9058e2e2896902c620843cd881714021bf44b2826912ba11d44af80dd0b6e173423684fd11ae25543e8431d877a0edc2f989690dc224e45b18547063a15f43ac889f110a1a4c21a416392ba11dc0b1847501a9058e4ae85db077a32741db89650baa115c6778d890aae336c2e2896915da12840b1895f0786091c0578c8918020f7426986bd079a114c12d86cf06b20ee20b1c5f302c62d922edc9650baa115c6778d890aae257466d85c515da12842408c8909de327423a83c3015e30041ee84d30d7a0f34229825b0d9e0d641dccdb313ee2f041dc45d98f521234222456392a2158a2eac2bb0b8b25ac2e28a81107a1b3409886fd0b5e064c5358733086e1ca22e7c77b06c117164b2826307b1079628181e48b67053c2438b748b5f23ec54445ad9076129a2d1c11f107a0e9215bc141056d168647987ae81bb085c06e42238262088a2bdc2210f0115e64b3887b049d035606a895e8ac72554152455d969204ca156c2ad19c515665c780ae8aab24e441c454b914a19da2a3c3b7077a1d4229dc78908bd148613686948a370424085884a8a3305cc58444fd88e62e7222ac4551555118e231896a896f18fc25b879089df085c16444c9962a1512175c35901a60bac644449792ce1b342ac430b87fa0c2c355435d81a60d72242cc910341119e5848b4888c70ef42bd41a189f206821aac6eb06a911565e08776888f259466d89a6886f14ec4b5441d855e20cc138896c87ef1cb4399882e87c325b420183e287330fbc5584385888e362428d407392be01cc0708454845b1a142ec412192c2249c12b893d0242184a01bc22d006e0e1a00dc69f00350dde34f871d16ea053a1afc16505150d765b989930a950d5650f87f0840f33ec3688d0f0dca292c103434b87fa0fdc4bb434983f210e214ec67f053a34441e48347873a081a19ec313060e29aa179c56319de33da16ec96309fe0d7a154cc890a5227bc2a589a6817f25741ae80bf017600ec154418b97322e6c0c2818b03010b264b583bd144d0b1664884ee857f324c29442b7824e1c9214ec385066d09961328986853712cc3bb8a331635096e6008b24844b35e44778d7a84470e8412d41e18916065429f41cb829e072c5ba41d383ee103c1878a8a839b01f455241398a5227bc2a58ce3027106ae5c38554827335a4290813883432dcc2a581958d1232920c9c2af07b105c64b5873108f905562fc833906d1053e1bb8b21159e26ec04040c18d46030209cccd912ca35a448a413392c215944e84121835e2e5a077caab03021dda060ca370b42) (ReplayFast.packedGroup 6 0x18668b8a0b113625144a382788097257403084e500da0aec0368c9d00962bb44ae84a1078602bc269806117821e5c5d7895f031e063405b8c890aae027466d8c01038613c44b58131036a36242fc84770232040c0b880f90b9a172c2e0846d1a2e05bc0a4834d1aaa04f4575800d1922329458a8db3050e35a429d841f0166035c0a3406d80962bb44ae84a1078602bc269806117821e5c5d7895f031e063405b809d19b6259460081c3137a11dc67780d515ce115c68b83010622033413181b512d60464081897301f20e7c1cb857302ea01b2066cd891b6627e2036c06d0209027604e896902f22574030847701aa2b9c1898a6b0f0a13f205bc39912d502764b58131193a012c576895d09420f0c05784d300c22f043cb8baf1802070c4af81b5031a063c23b8437023211f40818171191203e437e82eb0aae20f436384f10292122c0b2814080c3033403089691272171c2e6898b0fa61882030c0b71912012c576895d09420f0c05784d3079a2ebc0928cdb00c225ac098895f013a121425f86af074613c42298965019a35546c48cef04c6115c3678cfb01ba343c68b8a4b073a36cc44c412580c225ac066896909de107c3a2847317610336030896b026235544ae895f15da128458183c3015e134c1e684bf0d5e012c5d783a3016e32242788565084636242fc8b810b5e345c04e8c91178213e40f08c0107722aac5b485290a8a03344b28cdb19c633f44f086e314960e741a78db31aaa172c2e385c10cee0d3431f86050c1211b44cc822b088e00446b440cd8dfa20f436687390e5102de5d28061890e02dc37e806103ce0552030c95d12d6049464e804b16062bb425083c3015e134c1e68baf001a034c0308557019a336c5b98965097e1abc1d180cb091604c45ba856517ae257c2118d8912d210dc23e8a8919120b641cf839719222f046aa8ca5180212cc58a8aab19c6090c67e86e312be25a41da830b1ad209a44ae82e5012a21246d983e1053a0fa456689b116822422092cc9d00962bb44ae84a1078602bc26983cd175e003406980b70aae033466d8b73097e1abc1d180cb09161bf468b8db3024a079c0aa40cd8096257405b895f124e20f43bd86c70d9a221c0b582ba816f018464e804b16062bb44ae84a1078602bc26983cd175e003406984bf0d5e0e8c0658b750aca2f5c4af84231b1225ac2fc8cef0aae122c10f8095048e32246488ca5162a151467d86e30e560334025806112d6257c4ae821f048e0c1c04a812d02f21b342e0847316ba107c5c880b6825b249c4ae85f912d215b40b540cd92ca336c4a08457079214545e08c0109662aac121867907520adc23b80cd067204b215bcdb30ae9087e64e804b15da257425083c3015e134c1e68baf001a034c25f86af0746032c2ab848b19de362468b821f1a2e32740258aed12ba12841e180af09a60f345d7800d01a612fc35783a30196155c24586fd107a05042588db302ca359c64e8b0315da257425083c3015e134c1e68baf001a034c25f86af0746032c2ab848b16ea15945eb895f084636245e084b318022aac649881f1aa9087e4b28cdb08ae2dcc3678cfb1a1e292c28a821f191232446528b15069d087e4b58131074236cc57b41658d9a249c4b581310b5e0ffc2b584e6828325ac098804b001a32744b48d69086e16bc6448c91194a0b82030c6fd00c205040f38154828332740258b0315da257425083c3015e134c1e68baf001a034c0d7855712be01840b2814119b62dcc25f86af0746032c2458057191232446528b1519c633f4371809512ca2a3c172848f06de2dd42b28bd7084636246b48bc11aaa30042598aab048636cc14e414190be1bf44b585f9124e1b3441e877b0c9a221c0b5896903ce087c2fa80d70c02196c2aa840702820a9210fc65f0cba20da0b5c83d12d61b3437e81310bf210dc23e85af05ae0adc5868b930a1d05960308c9d00962bb44ae84a1078602bc26983cd175e003406984bf0d5e0e8c065855709161bf468b86c71b66336c5b9812503ce055621884fc824b25ac098800d193a36242fc89691ad210dc6448c911aaa329458a84471af235ec47885cb0b8e11b45ab4061993a012c5818aed12ba12841e180af09a60f345d7800d01a612fc35783a30196155c245896b16ea15945eb895f084636246778061048e32246488ca5162a151467d86e30e56049402581af12d6257c4ae8061048e0c1c04a884908ee15ec37e86cd014605e42e085f508e602da092c96519b60d4422b83c90a2a35545e08a1b180212cc55582430cf20ea46d9827c816f035c41e892704e21bf42fc80df054a1efc17b84a312aa25c439880650dce0e32051c83d12d625743668271026225a423e84030b5e0b5c10f816b161a02dc4a682a280c333bc64e804b15da257425083c3015e134c1e68baf001a034c25f86af0746032c2ab848b1b12345c0b2847312ba012c0d7867d07da17040aa89470dfa17d441e83ff02f21a145d882a50e7621643a087bf00c211141318443024a1044051416592ca336c22b8b730d9e33ec6878a4b0a2a05946d9889882cb25ac098800d193a362421b8c891922329458a834e82ab1bf42fa883d02f2035c366896b08ee0fe40aa80a107ee047c2d1816515221c9c3af805100ca0fbc55843ff8d9a25ac0988437151216bc2d187290e66))) (q (ReplayFast.packedGroup 6 0xcc42ab8c9d12ce12c46aa84bf180233bc0b4814e81bb011c056869b0be625a41678967019a219c37e890308161d6c3ab8755080e2ccc46b892f015e178a062c96909fe1bf4433840b0eae02bc2d287550eb21a6c481850b13861fec2158a1111ae18ac0fe8a350d6610a415e8146815f25141d74047802e336c6008c8916ea0ccc25f896b12ca25b406e8bc106621abc219895d018a2c041938797164a13c422984091b66011c68b8d89015e1214006844881b30e7c17840c58812098c50a808d0eca0362023c96d0606011c00780c507a903764b58c01002e259466d8c891b1213bc68b8b75029e2dd419984bf0aca2f5c35884331b66134c1e68b2509e2114c05784850bca2f045e540d9877a04c429081131259005e4b380ad12d225ac4ae80170742036406680dd12ce05e443384ff0072249c366883d0dfa29ac217840b0f0a251c4a287190eb61c6c3aa8497082622ac16a831f095219ac09040dd92d6005c1078ab081b32e9400b40a18aae32746448b75066612fc2b28bd70d6210cc35e8db312da198c5e0800d06621534173401792d202b44ae80dd02ba028400b8d89107a057437e80ad09fe219c20e896712d225b406e8409096235546b38c01147e345c08f8158802f25144a3883d0dfa13fc433841d12da10244b386cd124e25ac0988a270be61e3c4e4842907760e7c03b88ab161a139c06c84130a020bec2548257035e196c0ab80cd0ff6005c0a341598aae32746448b75066612fc26986af08661af46d9896d0cc62f040068797164a0b9a08fcb75029d02860ae80ad12d203744b38179107a219c27f86fd106e1e140508a3f083a25b420486cd124e25ac09888930cc61e3c4e48429089622ac27384b501b215ac1768261023e12a43b481f902b2073c0df829106c505764b5896d01ba10244b48127877a259c4b68a27111a112409340dd92ce1b3449380ad12d225ac09882cf0d36260c0ae80ad1306259c366892712d225ac09883bd01ba1c243808703071612d206ec96b077a02b44c1869b12d20b3c098845d02be251c4a280dd0949057e4c184ff0abe1e0c227415d8dfa240c0af894501ba2dbc0ae415f92061bf4433869b0be60b3c4b383af016e102c34b81de82bb240c37e88670d3617cc4b386cd124e06c446d835303421a5a06ec5f3107a259c366892711f60e9403b88ab10e2255c16a87a30eda1dac091834d0cfa25e449787f6815b037468b8b7506662c0c19384d31ace25a46d9896d12ba300467780ad12ca336c22b89671aaa12c46c4815d1b122dd41998b03064e134c6d98ba509ca32241f883cd164a13c422980af090a17945e08bca82bb0f145e08bcb0f2e2c940cf85e5001a057a056cc0116ea0ccc581832709a625744af824501ba2f043cb8b25179636244b38969049e327449384b11aaa0f142b28d170846359c6d985570d7a2bb41c082b70dfa25ac098895f0742259c01c85f3036a01f41c3815d015a059c1958b9306bd0ade4e883b901a62aac64982e0848b037468b8b75066612fc581832709a61abc4ae895f0846359c4b481731b6630046448433056e32742ab86bd12ce35542588d8915da12642578177164a091417342b79aaa30045ba8333097e2c0c19384d30d5e3224219895d09ca0f3459284f112be037468b84231b660adc2f28c9109f207840ca86e51b122264525819d16d22bb415d42e18aae2cb4677848b0a3e067467d8a4b0da60d1a15dcc010aca2aac5e083b8856f0c9c2578aec81bb25a44b5895d12ce12c46aa8d8912be25b41238c89060e02541388b7506662c0c19384d31ace12fc6d98c010aca03744b68969056e25ac4ae896712be25b4123856512d212c46aa8d8918022dd419984bf16060c9c26986af191210cc2118d671b6633bc10b8a3f193a0f342ab86bd164a0d6424582bb12d6257c4b6895d048e085c2ab8c0116ea0ccc25f8b03064e134c3578c890866327435e8a3f079a2c941ac848b0aca35546c484231b6633bc22b86cf17822f2c2f28c91165a06741ce889907922a6c1218aab07722bb215dccd916e633ec3698aed095e17946488b2d19c60a741218aab17820ee215bc96b12be2574123883d012a0c1c138813112e227244b381790dfa249c36685f311562ea4027882113bd03764b28cdb01ba115c4b88c9d0aae196412f42b1920e35a213cc967124e1b2c3ce84ea84bf33bc0bb86af164a0e8c35e845306b22dcc67d86d302ca0ca458a8d17194a28fc58c424597821572115c3a90cf21154121421f90b620ec417419d99de087a062c409031e0674062421f8e56041467d419599de1b4c3678cfb08ae3364242407184ba01c2082c51f032a151207ec0fd020a1dcc4978b32840f008400f801912ba0254472415584e608740aa41e78c1e08944bc419f81960354229820682eb10b431441499aaa259c575814882df02842828bb082d7101c55182d482cb33bc671872b048905562f185e88293162c1aa40d5993a034c06a4147912e1eda0a0cbdf095e067c584413d992632944ed412d8aae2b62092c67d0c65047612f8307089904261c98242820b041c08484ce81fb046c08e84ce81ab155c5b940cd809625b205bc04b12d902ce22a8c92815f35546778457169502765d8817901fa125a036c9271762282c41e80770d9a20fc2b5894712960ac2025c4750095) (q (ReplayFast.packedGroup 6 0x44a013c69f0dfa001427a885f047217cc013815912620cfc2a1842082b318bc44285c9061101ce0398572822717cc4af842316061bf400284f50d8e336c42f80af1a2e2e2c089867d1af235ec11280c512f210e446e883b0b92298c0abc7c10f86164a089c56507ce12fc5eb86b10aae32746008487171610cc5ba867d15da1af419384af019e134c0bb809d0bca044a05fc1af017d054e1fe81b9053d05264b485d30f8e2a62093c96b024e2e82097cc010bc9048e41e85ce8243012c4b6411f8c1e089417f8366823b36cc68b8bc10eee2aac1548cdb0ef629a208ac85f0dfa0862089cc91165a0a1a07dc96d12d22cf44ce81f081e324c444240b790c60282056c56b0c25028e40d85c10b86109a050c95f09fe147204ecbd70aca159a036c8fb071d004e0098a2c80cb1b5c3aa833a80c3206c2a8403d908e0b9421740318c1e089419f82ca802f322464e855706e9004e138878715850016243896b002e00141da896b02620e1a002c96d002e2dd419984bf180233bc64480051aaa00f468b8061006200f427f896b12da005c37e8131000a259c2d7840300ee2bbc41e81611512004c4b5896d002e001420181270641004e4338b95083a224c2fc806510ce004c04e8ac101e222c4454826080cb231c337876905da01b2030c96519b6115c2c0800d031a063c5e08c9106621abc219806112d604c41cd4061993a2cb42ab86bd08a61b3c3728d89069e292c0ce8359164a1e5c019403d92da005c4b58131000a09c400786c502e100c60028c8912d625b400b8b75066612fc4ae8c0119de257c58184e5064e327426985570d5e10cc35e8d550062345c01e896b12ba005c002895f0062345c4b6813112ce16bc6aa84e516ea2c0c1938bad0806300441e807710e21d743ac87550caa00fc575858b1b1211f45e08bcb00c235a42f989670d9a249c05785af0026033413c85dd0ada22c445488d30cfa127c21240618aae2dd419984d3193a322425f8db312da05644e7825e807b259466d84570b02114c0068bc10d9e32443cb86e5165a2c941ac819d149636241a7403192da100c0cd812f03b50016032896d002e25ac09889671aaa30046448b75066612fc5eb85650d6210cc0188c9d0aae1af40b98db312ba33bc27f8867000a00c4032886709fe25b400b896b0262259c2d78d55180232245ba8333097e2f5c2b286b1086632742ab86bd162217cc6d9895d19de1b3441e807710ae362423e841d0eba00f41ec8d69001a2f046488331165a32941e68b2506b2122c0ce8105032a0e7467d8061107a1b3442b8b0d00ee249c2f9896b05b2088416f82d701420bec2b681af014502864a786e70142254a030cd17015a0182002c96519b6115c2c0826308a61b3c00683e11922135c5e08b2d066225041e68b2506b212140ce8cfb073a0f2450d8d89069e09f411580b71ad205946bc8d7b12520dc400280fb1a2e025418382e51af235ec1b8896b01b2098c34d85f308060ed41858a8d06ca047456680030d0e0c6c0e0856881f72c04576825c816f259c2d78b11059e004c066851b043102b601f8148814306bc453406580ca25946aa845719de00c42ab8c89193a30045ba833316060c9c26983cd164a0d6466d8b7319f6343c0568c91165a25041e48a1b097e2f5c2b286b108661af424586cf073a05cc6d98d8904fa08ac24c40658062155c6008c8916ea0ccc25f8bd70aca1ac42198c9d0d7a2c0c19384d3079a2c941ac848b19de259c00b896d12d604c458885af12be20f4438895d0d9a1ca43ae803f0b161b3c6aa8db3015e01946b48d89014209c41318d1719b21b945c28148814325ac098801712da2a241cb847d1b1200c44b385af1622257c41e88710d9a1ca405780651ad225743ae803f0b162bac5ba833316060c9c2698d550aae32742b28c8908060ed425f8db318020f840508bc11a2e2f2c185809504be33645bd406592ce1b342f9801304f2177445688b311a603ec0de403180ca25944b5895d002e00c44b6840304c6257c34d84ff12ce07dc0668a1100fe0a9c120847a80cb25ac4ae80170062257c34d896d0262259c2d786fd0be6100c41e8163124e1b34438898300ca257c34d896d09fe07dc201826307c20a344ba897b0a5a02da032c03d12fe14442c3883f021e013c479823d0b4216241b181d10c1a048c1a6403d92ce0b3c0098278806325b409885af08060124022830f062a04ec018830f0092259c0fb8403076a20f436686150e8604540c183570026044a018c9650b02098c06c8b39151a0f8450c803d07d20ad41448a75022a01940188572822723642ee40dd8e1e1c4c2ee40c58eba1d6c01f8ac6815b17945e08bca808f183c112849e8063054c0d984d0802f25b4056840916ea0ccc4b58017008e25944ae8bc106620f144b4896708ae336c2588d551ace36cc6008cef018a037468b8d8900622c041938797164a067c0068448806325b41318031156208343b740dd80ae011a062cba5008d02b64b48017008e2e946008b75066625945e08331079a2c941e2845719b6259c2588d551ace36cc67780ad1a2e36240cf85e51796053a056c96b041e2ac2023c96b0262259c0668017015a257402380dd12ca336c644896d0812098c6b3896910ce1bf4205811312ca259c1bc8a3f0189044e68b875b0eaa19545ba83331782) (ReplayFast.packedGroup 6 0x1a6c2f980050ade07642c44033884201842a0810f082224dc4988587141a07e43a7827f085a1434116402780120124002802700961b3401989270ef620f444389390c9a180408a850511ae1e8c0ea403382621b84588890710be1d1a013c0050012009c01987df095220f41b1403392d2001c00285f30012249c366813110e60334019868500ee1d5c33e84070ade16240ec869d11cd01de0d7813112d201ec5888095111e1ca401d87370b2202e454480e5026225a458883b506160e5c1cf83650696200c5ac40338012249c2f980330012249c2f98952806715b4003800912d21b3403d8131162221cc203883d0e51009e37e800912d2001400386cd00f604c443982e5124e17cc3bd883d00ee221c5868b93080d0026003800512ca0024013895f019a02da013c217137225b2004c0050012217c4b6804b08fe0012004c00912be13fc0028b670199002666d8087000e25b4600804915da12842d984d3079a2c9400b8557193a0fc435e845312ca081c06c8c8912d20ed41858095084635a417285f30aca36240818d55001213fc58182231b6617945e08c9107722cb45558ce3048633f4371829d00660dbc5ba814b151d00264b4896d0d3201242d989651802036404383b50be620c45ba8969000e35546c48cdb0942134c1e68b25002e155c64e83f10d7a114c0578c89000a25b4185809512ca0b946d98bc1179604bc6488b2d19c633f437180331606009c49b8008810f001c123896c80e7257c5b3820309ed01c649c8555168901660be805880c3257c262886b1112122421080598286223a024c0070092016410b83bd0262117202cc00512da012c4714049800e25a4024813116fd0126002896d000e205c024800712d20ed45138057104e25144108809128e20a402c800705ae001409888730be6249c3668077110e2c345c9840680b3009c2ab8c9d12da25a4003805719120ed45138c010aca2f5c58183e7097e1ac421986bd0616040c1cf82df05ae35546c48db312ca336c2298bc106620f345928017090e2dd41938bcb025e32445968ce319fa1b8c01940498142012a013c0cd004d00ce1f38bc106620f34592801719fa108c6b489690be615945eb800715da081c0388aab04860a746bc8acd06de0d9431f868715f202f2003c00712d500962f9854a800f0014003896d004a048447182c9111a10240934025800a001c20d841f01ae04c411c8431131617cc34c893910360a9425e8517102a06a416a86c90a6218243028b3f09cd001e012800712d20ed4098800512da2e9423e85af01f61c244b2853d124e1b343bd883d107e013a003c0050be6001c27f8033000a001c4b486990be6009409880af128e16bc37e80490b5216fc2d385c30b6a254433b89fb06c20c94208883b114a0c5c0fb87208093001c4b4896d004a0484098847d0be6062400285f3042a131427f88630d3227f414b814904f601240c18a2080931b1c4b280bb00d6060c2cc403389be1e243c58060800f1a642f98005015e00cc5008503000e16fc2e085a70b86206c33b849502560c9442f86db0ea5010e47a804e800f00cc5008005007e2c0c1f3803315da16cc269895f084617cc50089dd16ea12bc0bb809d18021794002896d004a2e9464486c719b606244b283dd0196324427c81e1147a1a6454e80af1a2e36cc5d28c891b1201244b4856517ae05cc0a980d91aaa001c09c8aab17821dda01fc90d025500ce01f802512d204c44a38a891b122e9423e839f1aaa00ca01fc5f30d3200144ef83690b4e254442f8596800f35e408f8365036605b400380f90c862c2a019cc890aca2f5c58183e7097e1ac46008433090e2dd419384d3079a2c94278800512da257c4b481530092108c34c85f302e602bc36382370482259466d803f08a6010c2d485bf0b4e19dc4a88aed0932298c257883b0bca2294059860f09f200ca021cc890aca2f5c58183e7097e1ac46008433090e2dd419384d3079a2c94278845312be108c34c85f3000a25a40b980af031214c433e8aed093212bc2f280b309f200cc08f81b315c635e41b7811f06ca016427440339ad205cc08e402592d20ed4002885f0d8e1bf44b2802509fe025c4af896d00660464202853d083206d413680a503f210e43ae80c5007e01cc37e800510be25a41da841903f210e408c8405014a257c0da853d026202bc2e485b9121a104c35a840705f615cc1688043010e27cc46382a280e71d1c23b8072806700143638cdb193a155c0128a0109fe2bb41ee86bd08a62c0c1f3817312be108c09b8b2109a6362460089651a2e2f5c1e685650be6088c4ee8b251b6617945ba80d5093202cc5968ce319fa2784371836b066e00cc4b48131086d00ce1218aab17821dda012c005004a1bf40f280a30ef9009600286c712ca1bf442f8557193a25a41da8d69026202bc68b8947024225b46d98d89004a11f46aa8c8902261a7c0138b3d08322f042fc8c0114a607e45ba800d087210941998c910b8600cc1988b2d0a62070c05382eb020a19f435e848b088e0894216411392d225b4098847d000a1b1c4b283b512be044c08c8b3d080a06d40c680a514b628843b4804300e5044e37e8005024213d44a380af047217cc34c81130f1625545318309107617242a54113800a25a40988025191235546c48db30242251c37e8d690146)))) (q (q (ReplayFast.packedGroup 6 0x9165b6824b04920a9a0b9c1b901420df20a1cb79001224ac12240a9838233bc66c8027164a13c41ac817303661b9437580a506fa02840dc8aad149602a445181430f750a6e4b486f716450a5e1fd86c507de0a1e362815a815324ac0544115822a06e213fc96d00fa10244e3828d07bd040e5b98afd02da057408140c992c6032416e40c181e61e8c24940a381822ab46bc8131014509a64b1824712be0d0416e425588ea29fa09bc95f0d3e04da0ddc96b01b209a44b4895f10ee11d4433852d0376100c20386fd00fe2524542858d0fda22e41558397060a031a0eec6fd12021d6451541d192ce058c5a981dc829b05fc4ac41118272093a044c9690222279419180890299047e2a1811e8293219c12a842e815333bc66c81490151062e57e80a1049e074208ecd6919de32242558a39124a04741e3867904861b042e985110106030a078cb1b01e22eaa0b8c12f170e26b40b840859672100c1318a6103162bec04286190eaa2a1213ecb0303562e1c408817182e226045794145970e2de40a282e3053505060a088cf15e509ee0bc834282a7241c37e80af0b0a17cc34c84111526145c0de88750dae190431d82d50516127c468815284f3257c37e8907027a219c23a840713fe1d4a133c8d7020a20e424a892f043e178a0f4c95f10ce07a2132c96b167e22ac41f8510829f107c0a7426190b611a212fc96912d60484241425d92a20c745024259907a128c3d542578d4e0f2a129c927107a1b34327424f99de115c57a42458aae2bf205bcb5b05e602da0a0cb01064e05044af40ef8aae336c57f80ee8483241c176847304ca021a111c8a3015224844888cf70302088a11bcc9d01a607f2116c55715f908ae55581e0844f33dc05b8a4b0a2a28e40668925014504ce677835916e606cc37286eb014a0be405081b9155a292c45180a91242244467b818102662bf2111cafd099a1ffa110c1830142292c55681b8828f1a64483814682071b945258102814f044c053421986b6029a089c11309b907060e084dc82072ab405d8102826704cc495420b84b219a2099c4670265080e4308a6681e7217c07941fd8aae05da0eccc9d0ffe07620f8c16919ed078615f82ac8273327409c41058bee2ad2060caad0dde029417c80a1037206fc6bd892901822462015c2090055028e0dc80a30209040e0dc80a30205077e37b83d083b3155c26441d78aae05a20b6c45702d9070e0e18afc83ab02840e8c919037d073e0dc80a08397098c1f04195959a065448c41c384160e4c649832c82271284089812e838306ac1f38558837f360c30b40a39b02028a0dccd810c2d06de64984f8814b362405241b59b12136a059c48b016506ce22980b282ef122c367416d8a7e1b42013c02702ed05a658a8ce48097094c09640098012012a0b1c16d12c1006e00d895e803f17cc0b140198032007a090c16912d10406090895e80f7040403d407380e6258a004c0090a9d06a61d180fe8347070c07f41a185220ba20cfc95110be1c1c415411d9ad235746b68d830f4e04720c2cb9917360614271419d92d60e844028388801300240974109821205f20cac921147101a60348598830733bc22b88a280d301a44bf413d8d32257c14c813c82fb33bc1ed40ed9606257c53080ec82e7155c5b94171804e2f7a0b6c56f03ae13ca0b4c40f0b32045c4bf416797822c12025c55d0b2a2b845ba804a82cb12f431f8a0682c724e42c2869916ed05866778457127d057e33f8ae482bb115c5ad4159920a1a920a9c8f50ee9053e0bc838282970a942ff857f0ced052667b855715f903ee07d83a719b2115c07c414792be068c14c80c8828705545cd413d875a0e0a00dc03103ce217400d4139827a338a076c0ed072503166ae80c4825b32740964137958a257a098c0bb0dde12c46b4412f8942072a093c2a304ca2afa092cd031a0a248416981810aca148a090c6a70689012e02589d0823f0cfc16a411d8a56028c0814119848619fa077ccdb12ca28e44878d031a0a248433c82d301de090a002c00512cd007e00f8021040e2ada08acd171439044e0b98bb2820b028417c410381420df2004c173001102e66ad80b881ff32742ab86bc81f7144c686826681f3342c1d440e58d1635fa066ca550dd9031652a8d728177286c37640b9943635ca05bccfd1a2102ce67d86d2815333ec688400b80161ac2053c00b0d5d02966d986f2814736cc22d40a19b661a3204ec06f0935021e4e3814680f703fc2c740778fb202a2039c5f3024901861bb89628037006c4af405987ba258a02bc34d12c5013e20681b68097009c1c0404986ba0352013c14f095d0016002896a801304dc590400788a61b42002c00709de0014013895f044e00240038969147e11ea019c84110dd009e4b680050066012c01381310dc210a437e885f05921d1a019c02708f625a2013c007000a085c013804b0dc2217c4838424804f001c10b800910821c2402480330d9a04c4493800512d20ed443984d9083214f40fc80270136033441f804f080e200c3a7404980ae001a019c009000e0de44b24027800e0de4004c0070012085c1de813108b90026002800912da17cc013895f0066012c1f2807280670014024800912da009c4af886b0d36131449385f3000e25a41da81310d9a01ec0368b11019a14bc02c803312be) (q (ReplayFast.packedGroup 6 0x4ca079c96903ea2f0464e81af1aaa259c4b1837b012e155c6b480051802289c3bc805b076e13b423689990266322401c83a10466022426a40bf82f600bc05f897d052e32240998929159a101c07940bf9aaa155c0e08027164a327406980a7035233bc06a80b30dca259c6b489691a06280c30c88a3087207b452587550eb62ab457d86ef072604e43ff8cf7044e04c4494811c805b249c05786fd107a01f4204833d10aa27d453582a70f96267c03787fd03f200b405f40f3950a0152060c929159a101c5488054817f127c293846d0f59028e204819b103228fc0fc81db144e04d40a640498012003c03e896306f2013c0248967083e1bf4131840911261124146818d123609045d8404f92c602bc4b3404992d20ae400780090dfa0364131826d00fa10244b18049128e224c15083fb07d20a3402b87cb024e19f4180804e809300241bc86fd04c601f42048963014617e42fd804907bd028e15c800f12d2098c136840900ae06bc03e889307f62b6c14682931712049a024c28d123605ba004c6fd12ca02fc05189670962258c6aa82b9001e25941bc8d1704da336c0028557001228045c3826308122f041ad8c9d08ae33bc60082a10892294c0c6800d025e1e5c59281a300921adc0c186e5149602ec052837d014206e455680b91ace093c57e892b19120fbc4ec82868013258c00280a30aae32744b384b1083e355415c800f12ca0de468b845719b633bc2118b8718020dec16e80d716062bb422f86dd035607044d680591782203c3cb80090d7a10e459280490d6e1d540c186e5149602ec052837d014206e455680b91ace093c59c813915f6030205fc26300fa1024022830f03dd028e4b180050572003c204896504c60de468b896903a6155c5e08b8706b632746b4845704da336c67784231802259c6aa80af01462804150858114a6015c006867d025e1e5c59281a300921adc0c186e514962ab437780a506fa02840dc81bf008e026c48c40a392c600145c3835b193a115c6778c0105ba2c0c57681ab00b226b400487970d7a2c9435b80490dca060c5258aad0dde02941be80a1037206fc1638919049e030409c409b846a0aec1274067837e06d41be83851afa03941638108801f003c4b3401792ca1dec5128a270bae0ba421f80770c35003e00b89650ef620f44b187bf0d9a186c3dc87b30136005c4b2877b0d9a186c3d987b900fa10243f0883d10aa01bc3df8963083e0824051860b092a0bb4187826b083a003c0338aaf0565026e04d85ab0b4e206c24a8001094e0f0451f809512b205fc117409b8812005c4b2877b0d9a186c3f08969013601140e683b303bd026e00b89650ef61b3430d87b30f7201f420487e1107a2154037809b0572258c37e86c7067a10e451f809504e223242038067054207d40f682fd1412015c1eb80be81832e1c6008393090e2dd2051c0f30411005e4b38963000a005c1bc826300fa1024051830f008a07ba051c41f0836035c057820301e61bf442f86e112a210e4253870f0826030412e4017802e25a4131840904da011409083b3039a0a6c1448892802f259c4b180af000a2e1c4b48bc106b635a41bc8d1708ae09b42118c01193a155c37e885f0d8e336c07f859f16ea04bc3cb81a3164a2bb40518a01128e160411a8d55001a322400b80d31256001c57e81030dca05741638a4b155a1bbc052837d014206fc48c815f04860e4c581803103c5028e4b1885f000a16a42d3895115da30045c38bc106b604bc3cb8b250346167c5ba86c719b6327468b8457084610f42cb8b03039e322400b8143000e057452585150146355207fc963000a2e1c5e0835b180204bc3cb8b2515da30044b18005170e25a45e08219150e03fc15c840906f21b1c66d885f0dfa155c64e80af1ad2345c22b826304da108c2c082a1046a355402b8c89002e1a0433e8359000e2dd400686e51256040c57e82c702ba292c55686ef014a0df405081bf1232057c121839316060b7427f89470551073e282885f0dfa035c4a886db094e1c5421c40a3993a32240a1815d14962ab405186ef0cfe0294121837d07260b1c0e741a183420ba414188928183238c23685b10b761b8442f86fd0b4e16a44a880c10c160c74164828a84d71dec299425d8dfa217c37084390eae241c079820312ce107c12e89510516298c2c1856f0e261c3c1c8891d09cd08d611a826b03390b263ce86b48587259c104c41f140902661ce809883df224c3b7854903de0a2452840db8766082406d42bb931e2bf20d3c6fd1076069a105cc8904150ae634c896282eb01f4161404f826a01f40ba804f071e0e5c3034175876e0eac1d8860706320ae40ba42b787662cf44468a2685531bf442f822503ce10b441d84390f8a20ca125c6cd0ef61bf442f8535152a10b41f987d900ee240447a831711ce2e7a11acb3d031a00e41d082ef033a0fbc11a878d0eba0d22105c4851256228c57e8a4b19ee092a098c8a3149635a41058aad1af204c20b9c953023d04c60988172849728e41544211873a33dc04cc6eb0132092a105cd6912d2228c5258aad0dde02941be80a1037206fc6bd892912320dc4105419d92d62cf40ce82110ed10ad605c8172855b155c57e41d583aa0df2101c94704050aa628a8925054703340b9429f8dca292c14ec6eb04972ab40b9c0a502e5) (ReplayFast.packedGroup 6 0x6b2004c9630be6258c002800112be1a7c27f8a53002610240048967124e355450b807f03d22af443386fd0aae32745c38b01038206ac600802d0cc633bc0c6818f001a2f043cb81a3164a00dc4b18893000a1a7c4b389270d9a11d443386fd15b60a3414982ab03f2156c21c87470ede2014203843b005e00a455481d0806f33643df80d5036600cc51f83ef1482345c64487830dca24ac40d8afd04aa0ac4046403392be1a7c27f81e908ea219c37e8a27076e04dc4c884250b56206c10089c912dd00b64b184ff0c02251c3bd86fd0246249c36680af03ba1a7c529802d089206844208a26805b186c12585350fb619f40fd811f0ade13ca004c00912c600044af801308120a82004c96512c60014000895f0d3e13fc52980d912ce0024009840919b602bc6aa81e908ea2af443386fd160206ac0168947136e1124018818f001a012468b8a3f144e0edc09b800f132100b64b1895f0d3e13fc4b380af142e01fc0f4847510ce1bf41bd8767005a004c204847510ce28fc4378813132210941cb82fd03f22a0c45c82ab01d60b6c063402d912a10bc0d3819911aa07fc10280f5087203744738406801f197c0b1400992be258c0098409015e1a7c27f81e9157a285c43386fd03ba13043de87d50fa603d421c85f3136e1d5c2098407001215bc279867d03e6239c359400988ea1bf44b184ff038a261446a819f084e00cc323400192c617cc000800f12c6002402285a70b52259c016883d01be00dc3df8855103601bc02a86dd030d015618789690ba6045c0ba402d92ca003c204807d00020c3c01688b8806f04fc131827e805b2e8c11f8a26804f06ac0308b028003258c00485a70b52003c4b3802d01be1b34493833d000205e440d87bf04b2098c15e87ca8003258c007802d000a00242d385a901be0cf44b389270d9a20f40578d55193a167c5ba85ab0812108c5c38c011ad201543df88550c36131c40d8aed00de000408980a700b2251c32f805b00be345c5618b03004e2c941d1803680b3258c00280090b4e16a44b3802d00aa2bb40d6805916061efc40d800101be20f442a806f0d9a249c263861b1ad2003c19e80af1aaa1bf464e859f16ea16ac2048423170e300402d8d17176220b4432865d00be00de0548c89006e29ba02fcd7b159a0b3458e828f03f213cc440807a80b71bf4204819b021a28fc1e0809f03f221bc03c852680ab258c00780090b4e16a406f833d04c61f2c14688928093115c6778963000a2e1c5e0835b18021e5c0d186b70dca2c942ab8c9d01aa060c52580bb014a0df405081b9155a02e404d8d66805b25946aa8967081200b4258844912c600145c3800f12ca00245e0835b06f2345c22b826d19b6155c64e859f19de3004006812f0f2e2c940d180d5046e060c3728a4b017602941be80a103722ab405c8d67049e2bf44958049191100b64b18005170e003c4b2800917820d6c1bc8d1708ae09b466d8d550dfa155c64e859f16ea33bc2118c0112d235a42c0800d15da04bc3cb8b250346035411b81830dca292c0168aad10ce1bbc11a80a519120df4495818a805b25940898b03004e2c9466d80d50306292c22b8d5512ce32746778d69155a1bbc01680a502620df43ff80a101da0e4c0dc891715d501264ec819c805b336c4b28d5512ce32746448143049e24640334009801200b44b1800512ce107c024800f0572016c500805480b70ae4004802d12c6259c5ae837a80ab259c3df8495124e1b3441e807d0812241c0bc82a508a211cc2708055109e25f4157808680ab05ac16a830f00ca12b4124823f144d00b64b185f3001e0ae40048049005a028c02b8963000a2e1c57680a702260ae45008a5316ea19f46aa8967128e251400786fd1ad220f42118c01193a0154157827704ea09c420e8013100a345c0238b03004e2c941d180a9191200dc0ad4055993a258c0028b8715da044c09782b91402294c5ba81af12ce249c3668d55001e155c4b48d6919b220f403e840919de108c600889307b21b141fd8bc1001a1e5c0d18b2501aa034c0598055012a024c5108d17133e07d43728311060203441558b0312fa02c4046813902860e4c6448185163600e417a805f0aa5015615c89631402294c007896907b200341fd86c5035e259c49386cd1aaa155c6b48cd9107a01f42048cef00aa01f4204819b147e0c1c40b826f03f2289c09a817f0349015668b86e5015a07d4155897d011a2bf44958c8900720e841068a5900aa022402d823307ae0a02056c967124e1b346aa8cd902f60a5c1768c8912562bf404684a9109e039c05680de814725a409d8121114100b64b185f30059023605b8cf714962ab437780a506fa02840dc8195037d00b60078969005a023409d880504bd00b64b1800505721c745ba8057035e28f44b380af1aaa003c4b48423001201241bd80970146345c16e8aed00b22c0c6b4883d170e300464e802d055e09dc13a885514d601bc432804701523224118815a805b258c0028b8705720dec57680a708460b7458181c10e3a2dd40138c01164a06a464e8057035e28f40048967124e1b346aa800f12d2012404b80a31a2e26b40d586fd0aae35a466c883d08121b141ec83fb001a2f04016880f017e2f0464e81af1aaa259c1bd80970aae35a44b48cd900fa30040fa82ab12fa03cc1068c890182))) (q (q (ReplayFast.packedGroup 6 0x258c0028001090e002400c8969076616ac0158c8918022e1c00b85a90b4e254401d86fd025e13741e68b25090a15945eb800b086613c46aa8947015e35a468b8b750d3217cc040803f000e1b9402280170002258c05780090d3217cc3078251006e16b401240458dd602941be80a103722ab45258b5b03c2094401b8aab0cee129c5e0864110762eac3bb404392ca20f43268495006e129a01fcd691a06341449087ef159a01340178bc1024900ee4b18001001200642d485a712a2005c2f9803b19b620f43268495006e129a01dcd5512c6001400c85a9002e169c21e8b03180200045c384870be6009c26e83cd164a00244b483b30b5600ac644856515da257c2118bd702e227445ba800b086613c46b48d1704721a64128864b0cee030c31f8643011e2b3458d8461005d00865768bc1009500664b480090766289c10a821b00321dec0108964807327445e08890804309443e487c70b3a160200cc96712d200241d989630002289c38482130be61a6402b86850cfa08e400c89650a6a20f436689270cea010c1fa401992c60014000848718022e1c08983cd164a2dd4199812f07e200244b48019042632242788947140202042f9869900ae1a1433e8d69002e345c11c856517ae155c5348a6319b620ec0f3802115e6274401c8aab005e355201cc963000a00042438b75170e02045eb8bc10eed008648b80f1175600844988641123a071c4758afa805b05a4113401992c60014000848716ea0ccc6008aed025e0fc45c38113079a2c942b282dd12be108c5eb8b0302e22744065869906f6140c2f980090452277c0c48d6912d2005c68b823912ce355400c877b103a1e24403895112ca336c0a58a47005a18fc64484cf17820514555802f1af6266443e887f10ad00de12887cd0f9e164a00cc00112c617cc002869912ce35542438b7506663004576812f07e22e1c08983cd164a159416e895f08462f5c581817113a2032c004822900ae1a140c48d6912d2005c68b85570dfa217c363883512ca336c41d8a8f00320dbc0168c89005e118401f80f0805f06dc5b982bf03c205b40ae829e805b00e41e780da802f25ac4b18005000200b45a1895f0d3217cc2c286770862002410b8ab9002e16a416140178c7616144b18203090e1a642f980570d0a005a016c96913ce00264b180010d3217cc37e885f12d6002401680710dc210e2016c001005e259c4b184ff10ee02540578037005a012417287be806f258c05784ff10ee025442f84750d3213144fe86fd047217cc16e818900ae0dfc4a3880902a215dc33e803b0ac210b44988488805f00044b182390d3217cc4af8095006e015441e877b08b218040168945128e062402b867d008a0edc4808a270a4a0b5c017896680ab00dc581895f1ad200044b282e5012a258c4b380af0092258c4b380af1aaa336c4b28c01000a2e1c0e083cd164a155c64e848716ea0ccc0d583f10d7a0254211885f0d3217cc2b28bd70efa062402b837f15da081c4a38809151e19f40b8836f13a2035402283b71202289c067836d000e32244958bc1055a05140ae8aab02320262004c6fd12c608e434c800900aa16a42d3802d12a20c740f28a63061225144a3883b120216f401240558012217c37e896304721a642f980570efa19f43428947008a27ac480805b008a24044f5885f0dfa08e42f9805508a210840b289310f822b5a02ac78b10be1bf42f9805512a21d5c2bf805880b7298c41d88a512f224c40b28a070842130c40a805480b3055c21c400990be1bf44b186990be628042818505005a01cc02b868500122434480805510761d5c41a843912a21f0c3e083be80ab08e434c85f3114a25e40a589310db60594598404990be1bf44b182390d3217cc2d485a7005a254418e84c30612101c04e890d120216f421c80bd004a164c3da80e91489011642f86fd047217cc1848107023605942488931085a237421c84730db6158a01bc95f012a00044b182390d3217cc50085031046202c016818900e6015c3428009076e24344808a27006e0b5c292802f12cd00de4b180010a0600b44b18967015e30040008005170e2c0c0e083cd164a15944af842317ae2bb40b889d119b603542438965040e28042ab8c9d16ea0ccc0d583f10d7a02542f9818900e62a3c00483b7121a240451380cf041e001c644892b055a05744b3836f1aaa258c5768d69000a300404c867f1782090c0a28aaa805f1bf43668253149e101c54888a6805b217c37e86990be6206c36d84390a1619dc2de85bb084d002628285031402217c37e82390be60c240958165097a18fc4988a77085a29c2000c96b12c617cc4b18967001200b401780370002107c3df8495124e1b3441e8045055e09dc13a861b098e20142528b3f04ca0e8411e40458812198c4468245144d00064b189670002257c004802d006e107c34f84ff14a6098c204844907c606340c7888d0522289c53a82ed039100de4b485d3022e228410d888d07a500be01689670d9a258c05780050002257c34f84ff14a6002453288630ef619d4450896903d6106c104881b08de015c1f5867d00ee186c0d08a26805b258c4b2802d04c610240048449111a0914513402d92c60014000800912ca259c4b1895f0d3e13fc37e8a1709820adc4b4890704121b842d48a788053258c27f81c5130a) (ReplayFast.packedGroup 6 0x1884497893506e5007612181d68037031428a82a28033241c4b18699019204140d8401794c2006200ac66d0685000e00389690806098c06c80030ba614440fb808311420f64034813b12c6257c27f800704c61a6450b8abd00fe25ec12d88b9006a03dc186824d04760172001c963000a007c2d385a90b56001c4b48d6904c6115c6778001090e2dd45c3856517ae002c34c85f31802000c500865f07b2072c0068bc112ce355426b835b12a60f3459281a9046e005426b89530dfa20f4366856d0392101c03683870e51005666d80d50306005c68b801b193a258c0028001090e000c4b4800704c60f640068c01170e100c5e0835b079a2c9406984570aca2f5c00581a919de08dc00f865f0be6259c0e584d712a6355437e85571ad20b9440b8307048e02545468c89125613240c18015013233dc57e8cdb0ada0a342038a030871006e14c803305be06ea00bc6e514962ab437780a506fa02840dc81bf058e2464127813915561ddc0404015959a0dbc2b480e31681000e4b38963000a00042f9800312be13fc2cd8685003e169c2d481ad19b6242c34c8299103611d4433800708ae155c64e848716ea0ccc600802707e21af45c384dd079a2c946778bd70aca009411b86fd1ad2005c003826312d2258c0028003142e01fc00a869912be13fc55e803d0be61d8c14c801f0b56100c16084d700660b7c0dd86f50c922ca200bcd17003a10bc4ff890d0872006c38a820a8007259c0038423193a30040008963000a2e1c24385f3004e13741e68b2517ae1594012855716ea0ccc1f886bd003e169c2d480d9000600e40018d1712c6007c2d380d91aaa108c600800112c600145c384870be6009c26e83cd164a155c64e8b7506660fc435e8aed1ad2001c22b8cef0d3215945eb81af0ec62f0427f80d711222c0c4e88145046e034c55586e503b21ffc00b8cdb124e1e0c2b68037011a298400440399aaa345c4b180af0dfa155c64e8d6908ae33bc2438b750be6159460082370dca00e458184ff035a11d410f890b19b603540c18a4b155a1bbc052837d014206e40df81e7123224341278149057500e664e80d31a2e2bb437e8d69002e336c41e80df105a00dc04b8a8e805b2bb464e8461004207643ff802c804b105c4e84009825a05a2001c969000e2ce4600800112c600145c384870be6009c26e83cd164a155c64e8b7506660fc435e8081080635a4131845719de1a642b28bd704d20b9410387f30c8e322401c818117820bac6aa892b046e00943bb84c9035e1d8c555818309fe090c5818169001233dc0018507013201bc4848998806f2bb42ab8c9d12d2100c6b482630032118401081d90ffe05a40c18161049e2ab448c86ef037e06d41be83851afa03941b7817d067a01d2015c557193a03e407d8679160606b466d401f800e25a4201826312c617cc0c4801f0ba614440fb808311420f640e5806900d601440298015138e0a14020401f92ce258c0028b87000215945eb800b15da044c1e68c01164a06a464e812f0be61a6402b867d000e25a4201804f1ad2098c22b848701b233bc5ba801f1402251c1f180391782355406981fd0056001c6778457193a30040008963000a2e1c08983cd164a2f5c2b2848712d204bc00f82630072034c00581a903fa35542018bc107c6135c50086fd0aae2dd404085f303121a641728817004a257c0808abd053200cc23a807f05be0b6433388b90c92105454282fd132d00ae68b86e50056001c6778457193a30040008963000a2e1c5768113079a2c945eb8565090e04bc01c80d3001606a40fe8d550dca155c5ba80810be61a6402b867d031235a42118037134200ec0018a61006a1ddc05a8aab19b61ffc00b81031606011c4cc803108ea12ec29c403b8dfa001c4b484031ad2098c000856517ae300400c8777155607640c18a4b155a1bbc052837d014206e4112804706de10b40478063150a186201bc00719de115c64e8c010002258c0028b8702260f3459280d30aca2f5c00581a903fa1b942438b75010217cc0c48d6912d22a3c00c8777155607643ff818314962ab437780a506fa02840dc81bf06de24640708a9f12b603ba015cb01003605143758aab014a0764110837c804b32746b4896908ae33bc04a8b39048e081c5478c8903020dbc495877709922aac0c1824303e2026200fc55712c600145c380010aca2f5c0058aed02260f346008b25035232742f98487031235a44b4800708ae03646778b750d320b741bd895f1606025c2118171151e274406981fd0012345c00c8461004207643ff8169030605841278515124a1bbc0528d5503a9006637e8023010a0c44045401781aa060c5258aad0dde02941be80a1037206fc163891908c20442004c00719de115c64e8c010002258c0028b8715da044c1e68b250aca108c5eb817113a2034c00581a903fa25a459c85571ad2121c5ba8247040e32240c0836f125613240108183178205a434183a702c203e428a8925019a06e40da80a106f9001e4b18001000e259c34c85f30b0a19dc218898b040608e4057841f0836082419284951036035c228801f0db21ef419d400792d6005c004800112c617cc00c85a90b4e2544021896712c600140008009003225a41d985a90b4e25442f98a27025e001c000856517ae300401c4007800e336c01b8674800f)) (q (ReplayFast.packedGroup 6 0x53c6b48d55170e044c1e68b25124e02bc66c8cef0d3217cc2b28bd701aa06cc0078aed1aaa2f040018cd9180200044b18005170e0d6c1e68b250aca2f5c00583a30196001c67780d5036600344a389650f7e053c6b48c9d015e121c5ba808100122c0c009801115561ddc5cd82c702aa228c04c839d19ee1bac11680a512560df464480a1048e0452008c00319b230045928963000a2e1c000856517ae002c1d180cb000e33bc06a81b3001a25943df814f1ad2327409c87ff016e33dc1ce801112c6001400189650f7e053c6b48969124e1b3466c800719de208418382470c36213c12189890cf22b34048829c8023345c525808d155a042c08386ef095604c408e400980063364600800112c600145c3835b079a2c942b28bd700160e8c065800719de03540d984230aae32742438b750011003e4af8b0109fe07740148abd128e00c45e08145155604e405b8cf70132340c682821d04e61fe40f98172801b2f044b18005000600042f98cd90aae32742438b750666300401383f10d7a001c6778b8709ba0f342b2842315da2f5c4b2802904fa119406a81b3160600260a2822315560e7409c87ff000e33bc67b80010aca30044b18005090e2dd45eb81451556108c00189650f7e053c6b48557124e1b3441e8cd9170e00241238d17011a04c44be8d028013327464482430cf2024455686ef014a0df405081b9037e0b1c07d89188007259c4b180050002000c0088a01128a251c004895f059e051c34c813d0156219c23588790d8616ac59f85dc8013258c0008005000616140038263090e2dd419986990be615945eb8b8718023554004830f0032003c00689d10cc62f042088891037a2c6c5d9400f9aaa002455c89630006001420f8011128e251450080010b0a1a642f986fd120e003c20884791526145c36b873f0e7a1b741ca85d1070617b40cb88a5107620ca007caed000e098c4b1801107c6135c6008001000a2e1c243800917820d6c1e68b250aca2f5c00583a30196000c500801519b6241c37e8557061e006455c8d170962161406c8b750be602040078b03059e292423a8b1b0cbe266c3bb895319122aac203802f0996359c46184fb11d1003e0038cef08ae30040008963000a2e1c1ad83cd164a15945eb800b0746032c35b86e50aae108c2438b75028a2aac0db8b730306292c05d80a506fa02840dc8aad0172359c1278017038500264b18005000215945eb8c01025e002420b89d0801300244b180050002000c0a986fd083e004413186990be6208440b845f070612dc14583e3088215bc31e84d70322184a004cd170006004406c800708ae155c64e8963000a00042438b750666300409783f10d7a2e1c26e83cd164a33bc11b86e501a6054c258826307c6135c5e08009120e1bf434c85f3059e06c412a8475001d00265818aed0aae3274211800712c60014000848716ea15945eb8b871802051455581d90ffe060c52580bb014a0df405081b9155a02e46b3824f002e002200ac83d029e1b34493833509461e143d5807f067a2daa008c96712c6000434c8003002a257c27f82cf02b217cc485859b0d0a006c07e89df0b0a355400884110a2e095c30286090bbd00464b18001000617cc002801512be261427f859b0d0a1a640ac82cf003a258c00080030be600144ef801512be2614258848716ea0ccc600802707e22e1c26e83cd164a15945768bd7010205044e880cb05ba2c04008800708ae33bc10b89e71ace0b041a08a27178232240e48145058a336c555817716e607840c18210803b099c13c401b92be09842224015802a259a00cc9630be601d404784110c86145a00ac963000a00042f980270aca2f5c600801513a22f04448401592c6000c002841f015e004455c80010b0a098c34c85f30dfa241c00c8015160613fc167815910ce11d413384070ea61b5c27d82d5025214e200ac963000a0004003800300222ae46778457090e2dd41998c010be6009c1f88b8709ba0f3459280cb13be107c13d8cdb0d6e155c21180151ace12c468b856517ae006c0c18a4b0a2a1bac052837d014206e45568d5480372bb45b98167036d0066483841f0b0a1a6423c8a930e7e1cf436e832f1036035c0cb8596802b02bc187858504c61a642f9840303ee2864153807f0f22164c318863b118623044568935064a0a541ca86fd08da2d342e885ed093d00464b38c010002258c0028b87090e17cc01384dd079a2c9464e85650006051c2118aed17ae006413e89d101a6001c22b800b035233bc11b8b03120e1bf42ab858504c62dd405784b102a600744b180050002000c20f84b118022e1c24385f3004e13741e68b25193a15940a3842315da2f5c00c827d13a2034c0038457001606a467782371606277c06c8b7500220054600800112c600145c384870be6009c26e83cd164a32745eb8565000e000c01280d308ae002c0d48cef046e051c59c841f0962108c2ab8b7515da02044ef8269040e32245e08181125635543bb84c91556060c121839d02d2058467b80bb00560ad200ac0171a2e0054230802119b6076409c817d02be060c0b0801a803b359c00f855712c600140018001028e3274003845719de121c5ba856517ae30041238c891aaa24ac2648bc10306051404c8aab003a33da00fcd17005a2e645cd8a61004617c42f584151406) (ReplayFast.packedGroup 3 0x12da25844ae896b12ce258c0028001025e15945eb8c01000627445e088908007000c4b180050f7e25940a780070002258c002800904a21a642f9800b12be043c580848716ea0ccc600800315da04bc1f88b8702260f3459280cb1aaa33644b28cef0aca2f5c4b48d6913ce084c68b8c89090a06cc5e086e5028a08ac046400b92c60014003800300121efc4b2814f12ca249c366883d12d2100c09d821311421c2410a8069100a064c1328b3f10aa1e5430d400992c60014000812f0aca2f5c600800913a22f0444840098aae32744b180050002121c5ba83331802000c3df8aed025e0fc435e800712ca))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x404000800a000008080001000000004000014008000000410200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x404000800a000008080001000000004000014008000000410200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x404000800a000008080001000000004000014008000000410200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 52, 58, 87, 98, 100, 122, 156, 175, 183, 205, 207, 219, 234, 242] 0x404000800a000008080001000000004000014008000000410200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j2.mp hpred)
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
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
    exact (j10.mp hpred)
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
    exact (j13.mp hpred)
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
    exact (j8.mp hpred)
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
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
    exact (j6.mp hpred)
