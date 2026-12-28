import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x63e)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x1aa1d42a815) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1021e43a869) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1be3446788f)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1ea3945a875)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xfa1742d81d) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1e23b4758e5)) (.fork (leaf 0x19a2b44888d) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ba35462895)) (.fork (leaf 0x1021c437869) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x420740c815)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1762ac4d83b)) (.fork (leaf 0xc21642b849) (leaf 0x11d88a))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1021fc3d85f) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1a233c48851)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x7)) (.fork (leaf 0x1822844f821) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ce35c678c7)) (.fork (leaf 0xd619431843) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x2023c4778d1)) (.fork (leaf 0x1aa25449815) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1e61cc31833) (leaf 0x10d613424))) (.fork (.fork (leaf 0x109151) (leaf 0x1a233c2884f)) (.fork (leaf 0x1e62dc59893) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(finish h)⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(bitC h 39 0 4 (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1f22e45a899)) (.fork (leaf 0x1ae1dc2c857) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x2642c81d0360680cc11012) (leaf 0x1d2394628a5)) (.fork (leaf 0xfe1ec3585b) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1d61ec3686b) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xb212423809) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x15269d28e))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1aa33462845)) (.fork (leaf 0xbe16c2b81f) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x14224447889) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1b235c64859)) (.fork (leaf 0xea1cc29833) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1622b448831) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1161bd)) (.fork (leaf 0x1b61742d81b) (leaf 0xc658523e))) (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0x1e23a4738c9)) (.fork (leaf 0x13224444809) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1da1b43284d) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ca2d452825) (leaf 0x1606b9296))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1da374668c5)) (.fork (leaf 0x1ca19431845) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ba3546685d)) (.fork (leaf 0xf21d432855) (leaf 0x13583a))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 43 [44, 59, 107] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(low h 25 [26, 27, 29, 17, 9, 89] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(bitC h 29 1 4 (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1822e45b899)) (.fork (leaf 0xb215c29817) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x2023846e8d1)) (.fork (leaf 0xfa1ec3985b) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x19e31c4784f)) (.fork (leaf 0x1d21a432849) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x18e15c23843) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14ee9628c))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1aa334628c3)) (.fork (leaf 0xfa1742681d) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1da3ac668ad)) (.fork (leaf 0x19e27c4788b) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xee1d439863) (leaf 0x105603262))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x13e26c0f81b)) (.fork (leaf 0x17a2c4568ab) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xc21642a849) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x2022043c841) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1a233448851)) (.fork (leaf 0xfa1b43582d) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0x6604c)) (.fork (leaf 0x15a2a4528a3) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xda1a432863) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1ae27c4c897) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x110619268))) (.fork (.fork (leaf 0xb615429813) (leaf 0x2023c440871)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 43 [44, 41, 11] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 99] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x17a2ec4d83b)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x102a03) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1a233c66851)) (.fork (leaf 0x1d61bc3582b) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x2023fc778df)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ce324638c3)) (.fork (leaf 0x1021842f851) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1a625c49883) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1be3746d8d3)) (.fork (leaf 0x1e61dc39853) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xe214426849) (leaf 0x20230440841)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x1b61ec2d84b) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1de3ac5586b)) (.fork (leaf 0x15623445883) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1e636c698c3)) (.fork (leaf 0x1de1bc3582f) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x15222414809)) (.fork (leaf 0x10d1a7) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xea19422825) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1722644a889) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1c237c6789f)) (.fork (leaf 0xfe1dc39857) (leaf 0x114e22442))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x17e2dc53837) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 93 [94, 77, 29] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1722dc5a899)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x2023846f8dd)) (.fork (leaf 0x1021e434839) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1a233c4784f)) (.fork (leaf 0x1d21c434865) (leaf 0x129822))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xba1542681d) (leaf 0x122814))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1da3ac728cd)) (.fork (leaf 0x11518d) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1021c436831) (leaf 0x103e00260))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x13e25c0f817)) (.fork (leaf 0x1d62b45588b) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x1b21642b849) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ee39c638a7)) (.fork (leaf 0x2022043f871) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1c234466891)) (.fork (leaf 0xfa1b435865) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x5702e)) (.fork (leaf 0x16629451883) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1a232462889)) (.fork (leaf 0xe61ac31843) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x13e2644b893) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x10e615428))) (.fork (.fork (leaf 0xae15429813) (leaf 0x20238440861)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x17e2f45d89b)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xee0e41b833) (leaf 0x1da39462865)) (.fork (leaf 0xf61cc3583b) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1a233c668c9)) (.fork (leaf 0xf61bc3584b) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xb214424809) (leaf 0x2023f4768dd)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x10f1c5)) (.fork (leaf 0xfe17c2b81f) (leaf 0x124818))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1161ed)) (.fork (leaf 0x1a224446889) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1c23646a859)) (.fork (leaf 0xf61dc39833) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xee1cc1b833)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xf617c2d81b) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1d239c64869)) (.fork (leaf 0x19226444809) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1e635469893)) (.fork (leaf 0xe21bc3582f) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x14620c11803)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1da3746688d)) (.fork (leaf 0x1ca1d434865) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1422644b889) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x105175) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xba15429845) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 93 [94, 95, 77] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 59] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 45 [47, 61, 13] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(bitC h 57 0 2 (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1822e45a899)) (.fork (leaf 0xee1642b847) (leaf 0x11a804))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1da3a4728c5)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1de33c4784f)) (.fork (leaf 0x1d61bc3686b) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x105147) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1be27c4b88f) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1aa334648c5)) (.fork (leaf 0xc217c2b81f) (leaf 0x123816))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x11018f) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1b235c6a899)) (.fork (leaf 0xf61d439833) (leaf 0x106e06262))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x15a29416825)) (.fork (leaf 0x1da2b44682d) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1822f45a8ad)) (.fork (leaf 0xf21642a819) (leaf 0xc4581300))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1f23a4738e5)) (.fork (leaf 0x18622c41803) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ae354698c3)) (.fork (leaf 0xe21b43282d) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x2102202402803004)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1da374688cd)) (.fork (leaf 0xda19431845) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xc611421803) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xfa1d439855) (leaf 0x11161b268))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x1da3345688d)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 43 [44, 35, 59] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xb215c2a849) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1021f43a86d) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1c234467891)) (.fork (leaf 0x1d61ac3182b) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xb613425843) (leaf 0x2023e470881)) (.fork (leaf 0x14227c4c821) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1021842c851) (leaf 0x12589a))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x16a2644a893) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1be36c6989b)) (.fork (leaf 0x1e61ec39853) (leaf 0x10c611266))) (.fork (.fork (leaf 0xe214426811) (leaf 0xbe15c27847)) (.fork (leaf 0x1762dc598a3) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x2023045e8b9)) (.fork (leaf 0xc21742d81d) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1aa34c62895)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0x1308b0))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xda1341680d)) (.fork (leaf 0x1d22a452889) (leaf 0x1646c1580))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x17627c4d893) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xfe1dc2b837) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1822e45b8b5)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1021e43a839) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1de3446788f)) (.fork (leaf 0xe21a432849) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x102145) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1b62ec4d893) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1a631461883)) (.fork (leaf 0xc21742681d) (leaf 0xced96242))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1e23b4758ad)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ea35462855)) (.fork (leaf 0x1021c437831) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1d62ec568ab) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1b21842c857) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1d239c638a7)) (.fork (leaf 0x1021fc3783f) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1e2344668c9)) (.fork (leaf 0xe21b43584d) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x4e01c)) (.fork (leaf 0x14e29451883) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x19231c62889)) (.fork (leaf 0xe619431843) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x10ca17) (leaf 0x2023c4768d1)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x10de14426))) (.fork (.fork (leaf 0xae15429843) (leaf 0xea1cc2a853)) (.fork (leaf 0x1e62ec59893) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1f22e45a839)) (.fork (leaf 0xee15c23817) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x108133) (leaf 0x1ea3b4728c5)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xde1ac3184b) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xa212422809) (leaf 0x110a1f)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ca35462845)) (.fork (leaf 0xfe17c2b84f) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x1a224447889) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1f23646b859)) (.fork (leaf 0xf61dc39863) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1622b41882d)) (.fork (leaf 0x16e2d4598a3) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1822fc5d89f)) (.fork (leaf 0xbe16c2581b) (leaf 0xc758723e))) (.fork (.fork (leaf 0x10a139) (leaf 0x1f23a4738c9)) (.fork (leaf 0x19224444809) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1b635469853)) (.fork (leaf 0x1da1b42682d) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x11620c05803)) (.fork (leaf 0x10e1a5) (leaf 0x160eba572))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1da3346288d)) (.fork (leaf 0xda1a432845) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x114197) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x10e1dd)) (.fork (leaf 0x1ea1d432855) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x17a2d4568a5)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 43 [35, 59, 11] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(bitC h 24 0 3 (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 45 [47, 37, 13] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(bitC h 27 0 4 (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(prev h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1f22e45b899)) (.fork (leaf 0xee17c2c857) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xfa1ec3585b) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1de37c6784f)) (.fork (leaf 0xf61bc3686b) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x101147) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x17e27c4d88f) (leaf 0x14f69752c))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1ca354628c3)) (.fork (leaf 0xc217c2d84f) (leaf 0xd259d338))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1da3ac5686d)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1e61dc3a873) (leaf 0x105e04406))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x14227c1081f)) (.fork (leaf 0x1da2f45688d) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x17a2ec5a83d)) (.fork (leaf 0xf21642a849) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x12622c41803) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1101d1)) (.fork (leaf 0x1da1b43584d) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x73066)) (.fork (leaf 0x16a2b4528a3) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1da344668c5)) (.fork (leaf 0xd219431825) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1ee3cc59873)) (.fork (leaf 0x16e27c4b893) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xf21d439855) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xe615429813) (leaf 0x2023f44087d)) (.fork (leaf 0x1ea2f45a8a5) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 43 [44, 47, 59] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(bitC h 39 1 1 (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 90 [94, 82, 122] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x17e2ec5589b)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x10617b) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1e2344678c9)) (.fork (leaf 0x1d61ec35863) (leaf 0x12c828))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x2023fc60881)) (.fork (leaf 0x1822844f899) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1021842e859) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1a626c49883) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1ba36c6985b)) (.fork (leaf 0xf61cc31853) (leaf 0x133836))) (.fork (.fork (leaf 0xc214426811) (leaf 0xda19426845)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1518f2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x118a2f)) (.fork (leaf 0x1b61ec2d81b) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x15623c45883) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1b2354698c5)) (.fork (leaf 0x1de1bc2782f) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xde14427847) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1d22a453889) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1ca19422825) (leaf 0x1288a0))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1b22844c889) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xee1cc2b837) (leaf 0x115623444))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x16e29c4b837) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 93 [95, 85, 77] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(bitC h 60 0 2 (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1722dc5a839)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x2023846f8a1)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1be33c6384f)) (.fork (leaf 0xf21a432829) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x14227c4b88f) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1aa324628c3)) (.fork (leaf 0xfa1742a81d) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x19e2444788b) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1be3646b8c7)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x131832))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x4207c0e81b)) (.fork (leaf 0x1d62ec5588b) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1b21e42c857) (leaf 0x11e80c))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x2022043c871) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1e234466891)) (.fork (leaf 0xda1ac3282d) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x5b036)) (.fork (leaf 0x1662ac51883) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1b234464889)) (.fork (leaf 0x2c4388390660c818c21022) (leaf 0x12689c))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1ee3d479873)) (.fork (leaf 0x1ae2644b893) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1348b8))) (.fork (.fork (leaf 0xb615429843) (leaf 0xea1cc32863)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x17a2ec5589b)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xf61ac2d83b) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1e2344678cd)) (.fork (leaf 0x1d61ec3786b) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xd216424809) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1151c5)) (.fork (leaf 0xfe17c2781f) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1a228448889) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1f23646a859)) (.fork (leaf 0xee1cc31833) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1722dc1c837)) (.fork (leaf 0x1762d4598a3) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1b617c2d81b) (leaf 0x120810))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1de3b47586b)) (.fork (leaf 0x11e23445883) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xfe1bc3582f) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x12222408809)) (.fork (leaf 0x1ce2dc53827) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1ba3344684d)) (.fork (leaf 0xea1b432845) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1b22644b889) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1c237c6d89f)) (.fork (leaf 0xf21dc39837) (leaf 0x114621440))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1ee2e45b897) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 93 [94, 85, 77] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(bitC h 33 1 4 (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1f22e45a8a9)) (.fork (leaf 0x1ae1642b847) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1da3a472865)) (.fork (leaf 0xfe1ec3985b) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xf61b43584b) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x2023e47a8e9)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ca354648c5)) (.fork (leaf 0xbe16c2b84f) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1da394668ad)) (.fork (leaf 0x11718f) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1c23646b899)) (.fork (leaf 0xea1cc31833) (leaf 0x10760740c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x620bc1682b)) (.fork (leaf 0x1622b454831) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x17a2d45683d)) (.fork (leaf 0x1b61742d84b) (leaf 0x11f80e))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1d239c728a9)) (.fork (leaf 0x18624c41803) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ae35469893)) (.fork (leaf 0xfa1b43282d) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x2402803004003004)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1da3446684d)) (.fork (leaf 0xea19431825) (leaf 0x12781e))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x16e27c4b817) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1ea1d439865) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x1ea3545a895)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 43 [44, 35, 107] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 94 [90, 86, 30] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1762cc5583b)) (.fork (leaf 0xb215c2a819) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1021fc3d877) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1e234467891)) (.fork (leaf 0x1d61ec3584b) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x5)) (.fork (leaf 0x1c22844f891) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x19e31c61847)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x114a27)) (.fork (leaf 0x1aa2d44a893) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1be36c4d85b)) (.fork (leaf 0xe618c29833) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xda1ac2684b)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1776e75cc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x2023045e8a1)) (.fork (leaf 0xba16c2a81d) (leaf 0x121892))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x19a2444688b) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1aa34c4a855)) (.fork (leaf 0x10a16f) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1be344678c7)) (.fork (leaf 0x390360680ca18822024) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x17627c4d88b) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x106a0b) (leaf 0x11762726c))) (.fork (.fork (leaf 0xea15422815) (leaf 0x1da394668c5)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1021e43a859) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1be3446784f)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1b627c4d81b) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x18e31461883)) (.fork (leaf 0xc21742a81d) (leaf 0xce595242))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1e23b4758cd)) (.fork (leaf 0x3183305609c1202344200c) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ba35462855)) (.fork (leaf 0x1021c437851) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xba1540e815)) (.fork (leaf 0x1762b45588b) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xc21642b819) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1021fc3785f) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1c2344668c9)) (.fork (leaf 0xe21b435865) (leaf 0x12d82a))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x87)) (.fork (leaf 0x1c22844f821) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ce33c63847)) (.fork (leaf 0xd619431823) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x10b13f) (leaf 0x2023c4768e9)) (.fork (leaf 0x1aa2d44c895) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1e61cc29833) (leaf 0x10de14266))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xb215c2a853)) (.fork (leaf 0x1e62ec598a3) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(low h 70 [72, 66, 78, 86, 102, 6] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1722d44c839)) (.fork (leaf 0xee17c2b847) (leaf 0xb6565234))) (.fork (.fork (leaf 0x101133) (leaf 0x1d239452865)) (.fork (leaf 0xfe1ec3583b) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1d61b43584b) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xd212423809) (leaf 0x10ea1b)) (.fork (leaf 0x17e27c4781f) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ca33462845)) (.fork (leaf 0xbe16c2781f) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1da3345686d)) (.fork (leaf 0x16224447889) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1f23646b899)) (.fork (leaf 0x1e61d439833) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xe214427849) (leaf 0xde1ac1782b)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xf617c2d84b) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x102139) (leaf 0x1e23a473869)) (.fork (leaf 0x15224444809) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1b635469893)) (.fork (leaf 0xfa1b42682d) (leaf 0x12f82e))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1ba3346284d)) (.fork (leaf 0x1ca19431825) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x10d197) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0xfa1d432855) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x1be36c4f89b)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 43 [47, 35, 59] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(bitC h 24 0 0 (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 45 [47, 37, 61] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xbe1642b847) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x2023846e8a1)) (.fork (leaf 0xfa1ec3983b) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1de37c6788f)) (.fork (leaf 0x1d21a432829) (leaf 0xeadce252))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1be27c4d897) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1ca334628c3)) (.fork (leaf 0xc217c2d857) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1da3ac6686d)) (.fork (leaf 0x19e27c4780f) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1c23646b8d5)) (.fork (leaf 0xee1d439833) (leaf 0x105e04262))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0xf616c1d81b)) (.fork (leaf 0x1da2b45582d) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xc21642a819) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x20220438861) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x3a03c0700d119832048050)) (.fork (leaf 0xda1ac2682d) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x10614b) (leaf 0x72064)) (.fork (leaf 0x16a2a4528a3) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1ba344668c5)) (.fork (leaf 0xd219431845) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xf21d439865) (leaf 0x110619430))) (.fork (.fork (leaf 0xe615429843) (leaf 0x2023e440879)) (.fork (leaf 0x1ea2e45a895) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 43 [44, 47, 35] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(bitC h 36 0 2 (by decide)),(filled h 49 (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x17e2ec5983b)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xba56d236))) (.fork (.fork (leaf 0xee0fc1b833) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x104a07) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1c2344678c9)) (.fork (leaf 0xf61ac3184b) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1021842f821) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x16626c49883) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1ba36c6989b)) (.fork (leaf 0x1e61dc39833) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xba15426845)) (.fork (leaf 0x1762d459833) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x1b616c2581b) (leaf 0xca58d240))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x13623c45883) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1e636c69893)) (.fork (leaf 0xfe1bc2782f) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x19222424809)) (.fork (leaf 0x1722a453889) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1ca1d432825) (leaf 0x128820))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1722844c889) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xfe1dc39837) (leaf 0x11562326a))) (.fork (.fork (leaf 0xb215422815) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 59] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1f22e45b8b5)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x2023846f8d1)) (.fork (leaf 0x1021e42c839) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1be33c6388f)) (.fork (leaf 0xf21a432849) (leaf 0x1298a2))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x14227c4d897) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x19a324628c3)) (.fork (leaf 0x1ba1742a84d) (leaf 0x122894))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1da3ac728ad)) (.fork (leaf 0x13e2444788b) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1b235c698c7)) (.fork (leaf 0x1021c434851) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xee15c1b817)) (.fork (leaf 0x1d62ec558a3) (leaf 0x1686c9590)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xf21642b819) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x2022043e879) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1c234466851)) (.fork (leaf 0xda1ac3284d) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x5a034)) (.fork (leaf 0x15629c51883) (leaf 0x15ceb2294))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1d232462889)) (.fork (leaf 0xe61ac31823) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x16e2644b893) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x134838))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xda1ac32863)) (.fork (leaf 0x17a2e45a895) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x17e2f45d83b)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xb8569236))) (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1da39452865)) (.fork (leaf 0xf61cc2d83b) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1c2344678cd)) (.fork (leaf 0xf61bc3582b) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xd214424809) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1131c5)) (.fork (leaf 0x1be17c2b81f) (leaf 0x124898))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1181ed)) (.fork (leaf 0x16228448889) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1b235464859)) (.fork (leaf 0x1e61ec3b873) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xf61cc1d833)) (.fork (leaf 0x16e2d459833) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1b61ec2f85b) (leaf 0xc8589310))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1d239c54869)) (.fork (leaf 0x1922a444809) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1b635c698c3)) (.fork (leaf 0xe21bc2782f) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x18620c21803)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1da3746684d)) (.fork (leaf 0xd219422825) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1722644b889) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xf21dc39857) (leaf 0x11462126a))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1722dc53897) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 93 [94, 95, 29] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(bitC h 33 1 3 (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(bitC h 53 1 5 (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1822e45a839)) (.fork (leaf 0xb215c23817) (leaf 0xb4561234))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1da3a4728a5)) (.fork (leaf 0xfe1ec3986b) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1d61b435863) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x109147) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1be2fc4f897) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1ca334648c5)) (.fork (leaf 0xc217c2781f) (leaf 0x123896))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x11318f) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1b235c6a859)) (.fork (leaf 0x1e61ec3a873) (leaf 0x107607262))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x7e0dc17827)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1b617c2e85b) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1d239c728c9)) (.fork (leaf 0x14624c41803) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xe21b42682d) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xda13425845) (leaf 0x610a212422843084)) (.fork (leaf 0x16a2b4548a5) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1ba3446684d)) (.fork (leaf 0x1ca1b432863) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1ba36c6685d)) (.fork (leaf 0xea1cc32855) (leaf 0x11161b434))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x1be33c4f88f)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 92 [90, 96, 28] (by decide))⟩,⟨(up h 43 [44, 35, 11] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1762cc5589b)) (.fork (leaf 0xf21642b855) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1c234467851)) (.fork (leaf 0xf61ac2582b) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xd613425843) (leaf 0x2023c460881)) (.fork (leaf 0x1822844f891) (leaf 0x1596ab292))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ce33c638c3)) (.fork (leaf 0x10218428821) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1de39c6786f)) (.fork (leaf 0x1aa2644a893) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1be36c6985b)) (.fork (leaf 0x1e61ec39833) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xa213c2684b)) (.fork (leaf 0x1762dc59893) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x2023045e8b1)) (.fork (leaf 0xba16c2a84d) (leaf 0x121812))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x15a2444688b) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ea35469855)) (.fork (leaf 0x108a0f) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1d22e454889) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1b627c4d893) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1be36c6789f)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x1ba354668c5)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 93 [89, 85, 77] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x820c416811) (leaf 0x116a2b)) (.fork (leaf 0x1021e434859) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1de3446784f)) (.fork (leaf 0xe21a432829) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x103145) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1a631c61883)) (.fork (leaf 0xfa1742a84d) (leaf 0xcf597242))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x10f18d) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1aa3144a855)) (.fork (leaf 0x1021c436869) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0xbe15c0f817)) (.fork (leaf 0x1762b45582b) (leaf 0x14d86a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xf21642b849) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1a233464851)) (.fork (leaf 0xe21b43582d) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x4f01e)) (.fork (leaf 0x15629451883) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1d232463889)) (.fork (leaf 0xe619431823) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x2023c4748d1)) (.fork (leaf 0x10e195) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x10e615266))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xee1cc2b853)) (.fork (leaf 0x1722d4598a5) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x17e2f45d8ab)) (.fork (leaf 0x1ae1dc2b817) (leaf 0x11b806))) (.fork (.fork (leaf 0x720dc19817) (leaf 0x1ea3b472865)) (.fork (leaf 0xf61cc3585b) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1d61bc35863) (leaf 0x12b826))) (.fork (.fork (leaf 0xb212422809) (leaf 0x2023f47a8dd)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3883906a0cc19031442044)) (.fork (leaf 0xbe15c2781f) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x10e1ed)) (.fork (leaf 0x14224446889) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1b235c4c859)) (.fork (leaf 0xf61dc39853) (leaf 0x10960b414))) (.fork (.fork (leaf 0xc214427811) (leaf 0x7e0ec1b833)) (.fork (leaf 0x16e2d459893) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1b617c2d84b) (leaf 0xc758730c))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x1f23a473869)) (.fork (leaf 0x15226444809) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1e6354698c3)) (.fork (leaf 0xe21bc3584f) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x12620c09803)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1da3346284d)) (.fork (leaf 0xea1a432825) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1f23d4798e5)) (.fork (leaf 0x13225c4a889) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1141dd)) (.fork (leaf 0x2e83d03e0780ea1c832034) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1da394568a5)) (.fork (leaf 0x17e2e45b897) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 93 [94, 95, 85] (by decide))⟩,⟨(up h 43 [59, 11, 107] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(bitC h 45 1 3 (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 26, 122] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1822e45a8a9)) (.fork (leaf 0xbe1642b817) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ea3b4748e5)) (.fork (leaf 0xfa1ec3583b) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1be33c4784f)) (.fork (leaf 0xde1b43584b) (leaf 0x12a824))) (.fork (.fork (leaf 0x104147) (leaf 0x1ee39c6b877)) (.fork (leaf 0x17e27c4b88f) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1ca31461845)) (.fork (leaf 0xc217c2b84f) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1e23b4728cd)) (.fork (leaf 0x10d18f) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1f23646b8d5)) (.fork (leaf 0xf61d439863) (leaf 0x106605262))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xda19416825)) (.fork (leaf 0x1da2f45682d) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x17a2ec5683d)) (.fork (leaf 0x1b21642a849) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1e23a4738e5)) (.fork (leaf 0x14622c41803) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xe21b43284d) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xa21342580d) (leaf 0x79072)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1a23346284d)) (.fork (leaf 0xea1b432863) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1e634c59873)) (.fork (leaf 0x1ae27c4b893) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xfa1d439865) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x2023fc4087f)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 43 [44, 47, 11] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x17e2ec5583b)) (.fork (leaf 0xc21642b855) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1021f43d875) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1a233c64851)) (.fork (leaf 0x1d61ac3184b) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x2023f460881)) (.fork (leaf 0x1c22844f899) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1021842e851) (leaf 0x12581a))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1de3ac7386f)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1e61ec39863) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xea1942a845)) (.fork (leaf 0x1e62d459893) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x2023045f8bd)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x15626c45883) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ea354698c5)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x130830))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xba1340e80d)) (.fork (leaf 0x1722a452889) (leaf 0x1646c1298))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1ee1dc39837) (leaf 0x13683c))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1ee2dc4b837) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 96 [95, 94, 128] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 91 [75, 123, 27] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1822e45b8a9)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x2023846e8d9)) (.fork (leaf 0xfa1ec3986b) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1de33c6384f)) (.fork (leaf 0x1d21e434865) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x17e2844f88f) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1ca324628c3)) (.fork (leaf 0x1ba1742a81d) (leaf 0xd159b244))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x19e27c4888f) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ee35c63857)) (.fork (leaf 0xf61dc3a873) (leaf 0x1318b2))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1d62ec5582b) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1822f45d8b5)) (.fork (leaf 0x1b21642b819) (leaf 0x11e88c))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x2022043c861) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1e234466851)) (.fork (leaf 0xfa1b43584d) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x5d03a)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x15d6b3564))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1d234464889)) (.fork (leaf 0x101163) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1ea3cc69873)) (.fork (leaf 0x16e27c4c897) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1c23746d8d5)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xf61cc35863)) (.fork (leaf 0x1722d452895) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 92 [91, 96, 84] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(bitC h 48 0 0 (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x17a2ec5583b)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xb956b236))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x2f43e83f07c0f61c83505a) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1a233c66891)) (.fork (leaf 0x1d61bc3584b) (leaf 0xf15db256))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x155ea4290))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x19e324638c3)) (.fork (leaf 0x10aa13) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1a625449883) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1b23544c859)) (.fork (leaf 0x1e61dc39863) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xc214426849) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1762d459893) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x17e2ec4f83f)) (.fork (leaf 0x1b616c2984b) (leaf 0x120890))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1da3ac5586b)) (.fork (leaf 0x13623445883) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1b635c69893)) (.fork (leaf 0xde1ac2782f) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1322240c809)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1da3344684d)) (.fork (leaf 0x1ca1b432845) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1422644a889) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1c237c6b8cf)) (.fork (leaf 0xf21dc2b837) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x1da3ac568ab)) (.fork (leaf 0x16e2cc53897) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 45, 125] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1722d454839)) (.fork (leaf 0xee1642b817) (leaf 0xb5563234))) (.fork (.fork (leaf 0x2642c83903a0680cc11012) (leaf 0x1ea3a4728c5)) (.fork (leaf 0xfe1ec3983b) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xf61b43582b) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xa212423809) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1be27c4b81f) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ca354668c5)) (.fork (leaf 0xfe17c2d857) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1da3946686d)) (.fork (leaf 0x12223c46889) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1c23646b859)) (.fork (leaf 0x1e61d439863) (leaf 0x132834))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1822c456831) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3783f0600bd1742b04e03c)) (.fork (leaf 0x1b61ec2e85b) (leaf 0x11f88e))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1d239c72869)) (.fork (leaf 0x18628c41803) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1b6354698c3)) (.fork (leaf 0xda1942682d) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x640a813024043084)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1a23344684d)) (.fork (leaf 0xca18c22825) (leaf 0x12789e))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1ea1d439855) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x17e2dc4f897)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 43 [44, 59, 11] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(low h 25 [26, 29, 17, 9, 57, 89] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 94 [93, 96, 86, 78, 126, 30] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1762cc4d83b)) (.fork (leaf 0x1b21642b855) (leaf 0x11d80a))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1021fc3d86f) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1e234467851)) (.fork (leaf 0x1d61ac2582b) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x85)) (.fork (leaf 0x14227c48821) (leaf 0x159eac556))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ce35c638c3)) (.fork (leaf 0xe61ac32863) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x2023c4778e9)) (.fork (leaf 0x16a25449815) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1e61cc31853) (leaf 0x10d613266))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0xde1ac2784b)) (.fork (leaf 0x1e62dc598a3) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x202304588a1)) (.fork (leaf 0xba16c2681d) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x19a2b44688b) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ea3746a8c5)) (.fork (leaf 0x10c16f) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xde13c1780f)) (.fork (leaf 0x1762b4558a3) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1a233c6384f)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1b627c4d88b) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1be35c6789f)) (.fork (leaf 0x1021e43b869) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf9e0048ab916122cca1f2cb5715d22c0c1e643dd90321e7c44043db969624ac49687d90fc22bac5748b631032205c1e043d790b2216c5b143d3923e300449143d195e22bcc20243cd95c22d5a1e0c92f1252095a1dfcab512350ee62ed85c6872b2d44340892f11e90e3e5a8838f072a0ed619d824480f701ec3ec43b18246049412a43ad969a17d404a8242875717d42e243a9913a296c51843a587c20f7c12243a38bbe1f621cacb51168a0e3c244824505da0d8a1c7cb45091201e40794383968a122403f80f287030f541e9824486ff0e641cf825486fb3fc480042dd85ba38ba1bdc2dd1c590de616e8e2a86ef0b74714437585ba389a086c10d1a810dce0868d3e86e3043469e436f821a34ea1aec10d1a710b0e1618d3286b30b0c6984357858634ba1aac2c31a590d4e1618d2a858b0b1468a4351858a344a196c2c51a210cae1628d0e86530b14686432785b632ca192c2db19610c8e16d8cae86430b6c656431f85963242169c2d319010c761698c7e85ab0b5463942df85aa31c2163cc6305be0b1c62a431b85be314218ccb430d290c5e59f868486272d041894165967a0592183c8c114950c164b689f313810c0e380884c86031cec39e8b6285ff226c52d8a3285c7099c35e89630d6d046608c8b4685c339044618e4285bb388c0008e2485af201440388091016095c4a4894d16c50b3e0ee8b48804b2d1c08a802502350b3603c807485932ad4529409b8dba026c5a642c59a1209a468542c39a4e34a40b9cb4902e62d343b68b548583345c5cc8d18857f350c6a28151834e2d22086cd35054e34da07fccdd01fe337a005c00b19de337466f815100160b6416d8cef021a328c6598cc5001633c46668cd682a332dc5c88cb8821b337c66e8c991712326a005c2e1021a0b6c65a82d9194e0b5c64b82d3190e054416082c3058a0b2415f800b1ffe3ff460b400b8016309215fc2bf18650b261668c3c858b0b2462542c3858a316a160c2c118d505461678c78821b0b6c16c82cb05a60b546648ccb196e32e46598ca3194a326464d8c93190231cc08682c70586314c62a8c4f18860544620410d98c6317462f810d05b90b866668cda85bf0b7c61f826518810b7e1618c4285bb1c445a342db99520a9465542d985960b5c64a42cb85b20b6c16582c7058631946338c5f18a631546278c43029e310216dc2d518e90b661698c8285af0b5c16a82cf18ed0b5e1698c8485ab31b40018c6e85a731ec1338c7c859f0b041658c6885830b141608c58858b0b241628c4885930b341648c3a859b0b341678ffd1ff63052167c00b18450b3615f8c3085970b041638c5685830b141608c46858b0b241628c3885930b241658ffb1ff2304a165c00b18410b2615f8c2e858f0b041618c4485830b141608c36858b0b141638ff91fee3042163c00b183d0b1615f8c2c85870b0461a82c3058a3fd47f98c0c858b002c60d42c3857e30a2160c2c105863fdc7fa8c0e8587002c60e42c198560afe5a08c2680172cf460c400980122f5c00542bd80122f5400542bb80122f4c00542b580122f4400542a980122f24005400780122ec40054005800a2dcc00342a7800a2dc400342a5800a2dbc0034003800a2db4003400180022dac001426980022da4001426780022d9c001426580022d94001425796862cfc5af425596822cf45ae4251967e2d0c5ad4245967a2d045ac424180162cec004423f80162cdc004423d963a002a11dca11001508d6506800a8467233c003422f9196001a116c8c9000d08ae4638006844f221c0014225910a000a111c87f0015088643d800a843f21e4005421d90ee002a0ecc77b000d07463bc8006839f1ddc00341bd8eea001a0ddc74d000506e63a58002836f1d1c00141ab8e8a000a0c4c6f3000d061e3788006830b1bbc00341838dd6001a0c0c6e9000d05fe373800682fb1acc001417b8d5e000a0bcc6ad000d05de354800682eb1a9c00341698d4a001a0b1c6a1000d057e33b800282ab19d400141538ce2000a0a8c66f0005053e3368002829b001c33580048297001c33480048293001c3338004828f001c3328004828b001c33180048283001c33080048277000c32f80008267000c32e80008263000c32d8000825f000c32c8000825b000c32b80008243000c32a800082231904004410f8c720022085c637001104263058008820f181400441058c060022081c5890011040625d800881cb12c400440dd8652001206ac3270009034e1928004819b0c8400240cb863e0012064c31d000902be1718000815b0b8400040ab85ba0002054c2db0001029e16c8000814b0b5400040a385a60002050c2cf0011027e0c18004813b05fc002408b82fa0012043c179000902160bb8004810705d4002408182aa0002039c151000101c60a5800080df0524000406d815e0012035c0ad0009019e055800480cb02a40024063814a0012030c0a30009017e050800480bb027c002405b813a001202cc0730001015e038800080ab01b4000404180ce0012015c065000900a60318004804f0164002402580ae0012011c029000100860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x2d2a33cc7db169519de3f08b4a8ceb1ffc5a646738ff62d32338c001111119be5298b548cdb29345aa466b94962d5231dca5116a90af615e863a81ef03dc5a243e793f20f9a172c00105c919a61548a148ccf23e45a8466591ee2d42331c26902ad12f615484bc8cc30a9c3be465f84ce01d2078c0f1168903ee07d8b448cbb03cc5a2465b81ea2d1207cc0f916890d8e1b18b508cb3099401641e383c62d222c6c36116a10cbe002832e856b0ad42c641df83be2d22034c00300d1195e134874e848f091c5a6424984922d32168c00705a1092e1258b4c86d70dac5a8436986d22d421b2c36516a119564788b508ca70af4595465191ea2d42327cadd16ad19365708b568c970024599464995b22d5a323c7d9169519165718b568c872b7c5ab464195b62d5a08bc117168d045608a8b468b8f171c5ab463f8e5a2d1a31ec2670d6d18e63988b468c6f1c9c5a346338e5e2d1a310c729168d18263958b46865b00243234323953a141c51742d5865a0c8c67e8cff19ea33cc6668b4502562d1c66e8ce319a20b5465b870319710c8e1918cdd0c122d146668cd105aa32dc05d8cb88c3b0d141a582448c372d240d08171059d18565a4816f03d6079a308cb470572012c08a460d8986091208dc11b168d16a62d48c6086470c8c673458f8b1e3f12305c58f1f8518261918ce88b13162464645838b063272020cb51007601041b24607969a025c15c82428c0b23cc5a846039f3e2adc7d043a19d260e8474a46019b9620346e640d396a20d8c06983648bff38241578e068bef37646ed8dcb1b9a36fc5d68db68be73a4c4988e948bdb026404a85e58ff22d321b3c36716a1177e5a280f3171a03c22eec001078a15ea2e5cabb16a9170e5a8836b16ee0d9a029c0530d262d1a2bcc3c10af2095a0f2c1e5169116f65758ae916c516ee5a280fb16ee03da2dcc56f0322150215bc7810f120942157c2af056e2d344398b468b630a5c1434325852e0a1c18fc21b0432091216dc6db0e4d0b663c5878d04a10b2e1328678858b2d4454488f885872d2c3f08be90fb90b065a58aef0eb21f6208fcb4d0ed2201c3fe410d92c6257c12840ff968e04645c3811e81fb10ec21b8b6081af271460289c080170b042d8810d05860b4c69282c5064a0c7c00582cb05b20b6c6828cf31a0e32dc66680fd196e33cc64480d7168903f66488ca501fe32e465b8cf519e6326464d80fd0e162d1a07fccb3194232c46638cd701fe33aa18fc31f1982333466a4325999a0c9466b8ced0016341a2d8c2bf1a9d0b066b08d5f0b620b046a845b185a634841ac837306a30afc6a642d386a216c41918ced05a60c9466c45b19a060c8c6738cdd19be340467a8b9519e50c8e1698ccd19a90b561638cbc85a70b1c18f8cc2858f0c8c2d885b905a60b542d482c68b73162464745b18b06327a2d4c5a9168e31743498c5e8b5331740298c5e8b4f38540038e168b43393c0028e508b3316645a38f1f09563c722cccf1d140a3c7a2c8c5911f2e2a7c7ca459196a23e542b28f968b1f3f042838fbe8b173f8415e8fe2864f3fa40048fea864b0c7c66383270b060b64651431f864a162c2c4831e8b17160c65045899912322c03f8b4485c30b845aa424384862d322c3c3ff138116165a58aef0ebe1f622c1cc990132326a2c0ce8d1d423a8c7498e951d0e2f0473f457f96aa241c47f8a5283c30f14176840c83bb2d240ee808503c115f612b82a504a915ee187834505c915e644c88f88aef141c56685ce8ae3202440383c08ac324f45b1455792362494347853904ae24d45b1454f924a247c115868f04ad14e649985388a771f7c5a545099ee614247ba45399272095a299ca8b14f114ae0b980990fea090a1ddc3bb12622d42294cb4d168e1b3c39481890ffd148e5198bff1469147e3eb8b4a8a3b0ef41d982548a2f023c12a424d849a2d3228ac5cb16ad143e21480cd085d14360cd85530385141e5808b4a8a0b15142a78b6080a7014c5a44503817a030412245018996132412244ff8a8e15445b044fd928e254412b4181968e1cac0c0872689f70dfc1b244f9850e0a445d7884c89ef176c25f85d089e33dcc52f8f7489db15845498b5089c30ac426bc18d07dd10d61e3843489ab27ac4fc8b6289a725cc38289c089a32d342e185b104850ffe4b983fe89773f1c2fd8fc887d72d241f5857109732e6c0f1402f805e2d1225bcd7d1b2512d64fd89cc89671b3c3ff411d823a2d1a258ca4d18022942257c7570e9d05fe0bf81850e5912b67d482b51f55127e5d38286893712fc2e7443f9dc610fc772409b9ee63dd45348a6b04ad026604c809b168d125675b8eca88eb3cac1548f2c88bf3f2c22f446d978a1732235c803169911a625f85c688cb22d412b42bb85763f5222fc2bb1fa5116652c8a5716c5115e5848b0316c511565278b5488a3201c401444b961221b45994443949e2d5221ac5db0b91109e2048bb7081510965a4856f07d10aee7e782bb1fa1108e4b8888b1111107646c891e88371f143e18250882f1dac5aa44158f0a29ea0f3c1e71691104e4fd89c4839f06240e78256882324ac4968b62881f230c5aa43ff92e209421fcc337066209121dac34107690fde5788ada87eb1dac12843f384d21d543c0874e87df0a3c5d5828887db10f421c825487d72aec1f4c1e11691) (ReplayFast.packedGroup 6 0x91c5cd82488f93085c10a870e8f8f1da434447c584221d1a3dfc099012618da3ddcaaf0f3f2a0c53e47418bb61d023ccc1c3172e07223cbc2f9087210323c9c0d30e3e070a0cbc19704891e3e04c80970c6d1e1e25080b908ed12c62588b548efb1e0c3bf82508ef71b3c40886728ef319fc165477786ca2ed41b44775854e0fb20c1c183031218fa225c77f08951dce2e5856f0ee111465a6876908a11dc612b83c1116a24923b7ca37146a226c3b6c75d04ad08be51a822f145d1d964e889d908b11d8e3ae86788ec3224c338475b969a1d3c5aa475390a21e1442645798af22d423a7c6cf10121d362358beb0ce91d2e448869e8e93141c2ed86428e8f031438d41fb8bea17ec32441f583ea07ec1f6474594b6297412b474395de1902126cb4d04962e2c12644b9969212e41f447418a0e190239ec785151629fa399c8950d3d1836260860c8e631c8c38f807d084d1cbe17682e48e5b00c4061818f0cb11cae0b081c680df01c403785c48e532d5c2fa85c50e4f085c10a82448e4b0bc4172472383d607bc1f6472182e2198a0dfc1bf173a070238fc1eb03de0952068c0d1094211da38ecb5105f6157c1b1471b85560a5c0c682908e3300cc0d486588e2f22ec5aa470f869a0d3c122448b8916276c5a8470d887e3bc2384cb4501f62e0c32d46f780fa03da358cf4d1ed10de679e8f1306f11abe7748efc86eb0dd476c46ad9d7e3b62355cebf1da51aa674c8eae8d4f39bc74145a79cde3a222d0c5a70b411a966e88de68d4737446f646a187ba36ea34ccda51b7518c66d28dc086bb0d746c942bf857e35ba2ffcd551add17f615f8d688bd335546b4437586ea1ac4760437586ae1abc758435786421ab474d432185c217fc74242e185c20c841ab83751c710b861708e708643164419086ab1bfd16462c786a91bd1163e2be86a71ba515f61ee86a51b790f761ee86a31b4d0f761ae86a11b290d761a9835d1afd0e0642c800707ba1e7c1e0881711010d4e15f83531ad50b36133801307020b3215fc329057e355a016c00f001a099402683f9005901d613380bd00f2083c03a43bd90b2001c1ee43b3877a24dc4a083b30af9162e5928698863717f42f442638c62098a0b3c63102cd0b1e1638ce30636164467d4329858e0ca42c58ce4895b12b42c746b7895a1ada359c6b30d6d1bd67b88f848de73dc47c146f19ede3e0a377cf451eb51bb67a28f588dd73c242c146e99dc23bda373cee11de91b9676f8ef48dc73adc76646e19d723b2a36fce8f1d491b767488ea48db33a4475346d786ee39ea16ecdf305b91b366fa82dc8d8f37246ee46c59b8e3772360cdc91bbd002e0058d8a8d7f002c6c442c78d7e0b1c65f46bf9976334a193cfd9064d0dce7eb832686b33f647ee43519fae3f72169c2d31ae50c761698d7080170b4c0058d7485ab0c746ac42d38d7e0d441b9835905aa0b4c69146bf863a357235dc31d1ab50c9e7ed832685773f3415d458f9f7a163a35bcfbb0b1d182e7dc860a8d6b3edc30544ad9f2612b2359cf91095916a67c785a88b333e342d445899f1216222c1cf1b0b050dee78c837a88eb3c5c23a85991e4911d623a8f328d633ab4357ce970d5b3a042ffc2e11cd90dde71f837686e338f41b8436f9c760dba2d0ce3706ad0b861ba85ff0b4238d41708e448b43168472945ff9cba397a16ece0505b90d5670183548657380419545a79bfa0c821bac6ab06ea169c6fd85ff1c15169e2d38e188d573794354cdcf0d4f36e4352cda30d473644350cd7b06bb359c1a9c2bf1aa50ca667c831a857f164415f835d06a6346c67b8328857f0afc6a3459199c2162e65d8cce85bf313c16f437d989a0b7a193c37d064e162c7f34327864e3fba1bec37d0b22162c7f24591864e3fb2256c4ad1f4e16447ce44ad895a3ec22d4c5a91f4a16447cd45a9895a3eba2c4c5891f4616447cc4589895a3eb22c1c5830b323ca22c1c4751e6d0dee1bd85991e4d0dee23a8f3486f30de42cc8f2286f311d4798437786ee0de41708e4c86f3168472d43779cba399a1b8c37106ee0b8472543778b4239621b8ce5d1cc90dbe1b7837105c239221b8c5a11cad0dbe72e8e6286af0d5c1b782e11c8d0dbe2d08e5486af397473042dd85ba0d5c2ff8e1286af169c710435586f60d542ff8e1086ab169c70f432b86f20cac2ff8e0e8657169c70e432186ee0c842ff8e0c8643169c70d431d863a0dc416a8d1f06ad0c7615f8d4a86370c6c1b783550656347218dc2bf1a910b7e19085830b120c7416f831b0b5115863b08b4a8a7300fc5a244ab8eb21ed432b4361940a12ac5a340f5900a202440588070aae22d412b868f123e14e42b040f396a22d1401e80f501e60d845c0851c82af09a40d0817102ad1a7e00088bb1111173e0cd85b08af700042bd409184ce02cc048807489372d5c2ed849a886b2d5c1e385db086a2eac2e744af886a2d5a225c269095d108e133809500e90f8e1338079079201d2188c00108450026004844a85932d5418882c885c72d5c1f183aa80cb1c143d782e280b7019402d842c8d3b0174035842c8d3710cc5c3842c8d2f270c5f189ca85170a1c5d0828a8d2b2d2c3f08bdd0fbd17265ab85cf175617220bfc17f168d02c615280b08b9b17345ab45c58b8a2d5a349c5cf16ad1a264008b4c8d0b1ff45a646838fba))) (q (ReplayFast.packedGroup 6 0x228c5a84995881a2e0c203499390d217924c7c097085d263604b8b4680ff01fc5a2498b8aa626024c4c7b115e22b924c3ca3117ce28da4c2c7bd161a2b924c1c9af0e8a000c2248254930300f40e044fb96a20cd427d497f876203fa4bec00304ad25ee45f867092f32bbc57249779692078c5bd81e492d321540c3496796a212243e540f9968a00e424480f8929312244a4495d952229fa4aac48b13a610124a9c2af0d1116162c28b4a915f2c2c57248598e0221645a24311915e0c424a8c5610389215642888550385253e04b81168b0b1ec42c2494d8e0e0ffa381c94d004a143c12a40bb81761c0c5a347ab9cfe3a7474f85f31cd61a9a109c7ab04262d324a6cb470246023408d40638cba018c32d45678a86159a1d5cb5704220eaa4a5c3c3018a1274450494996a20bec2a58362928f070404581c292732d1c3048bdf0c6524d65a882f506d524ce04a83e288d32d5c2ed8468833306640e0492396ae2c3456c4329858e0ca40958cdc923b1bf43c189158d221de2489c893064524365a8858d177a0da2201c40317861012422c9fb0e02270222dc48b06c2116c4e547fd854e095a375c2fd16a11aee451867085ab21146b28b491aa221bc16a8d6d1b01180e30187fc891f123c37543799e72123c1bc45898c06162223ac48f08e9168642286ba85c3204c2d042df908a204c16f82e11d110dbe409836e8b1f211416f858f1bd90dc640983708daf204c36b431d908a0c72483c84505a90afe16f8845057d0b4e42282d28643211440982df06411a8642282df0d4115f642282df0af90d5e16f884510260d5c75745fd85be21142fe4591908a0b7c2c8490385be21142c78de686bb211416f835c86a7211416f83528653211416f8328858f211416f82c687bb211416f83dd1b810dd6422881305be0dd2359c6030d6512b630184ac8d6f180c35b45a98c0616a22ccc6030b311bbe79c86ee8ddb3ce4376437b891e0dea2c1c48f1e16160a480cf391e8123fe79c8f4291f71bec4b989c091f3067c0d1824491ef0a345c9828e835b06b40d7824491eb17dc6cf8da891e72a045438b629047208c40f825691e32d5412b8745116a1152477c2970336070207bc0f916ea03da1a4c8bb0691193e5868aed0c9d23b61e188eb87da109a473ce9307663a521cfcb51073e00e41b448e586720cfc12248e396ae1ef4587864890f33aec21f887891bf1d1451a48db834a2356155828c87370e6c1ce8b6091a3274c4e1467b8d1619ec16548cf8f521ec45a6821305560a3a461c2bb0d6a117c46148cd8ce62fc42f248cb85b229ca3d5c7ab1695232640486cf0d0915d62b78575118f2a2453e48c590a22d2a35fc895145d002e42286bf001621bc6b1400b863a002a422cd170ac23462301c60316a90b7e16f8b449027204c4228b50891f123c5a248c39fbe0c9a45ec6fb0daa18f245cc0b70562211a45bcb4501820a5c018865c808b066444b402f808a00bc32c48b383e222c6241848d16c11cae0f5872a8a53124c23b43f5968e2d3436785290bca1a441fa48ad891611f434b44e1816e138234ec8730f2e095207dc05b0d3a03ea455c0990db610b2454cb0d15c9229e1b089f7086504ae67a812b19e5220e441863a914b012c4fd8b46914311f423b40c7818e03144e148998df61bfc12843f384a21dac1f947f38fe62d32026c04d112f00c432c41638c7e058c31b489196a2095c3b7889b0466199a3facb4d0d9e1fd2446cb55156a2c3445a866f04662492445c02f00861962444c49d06c20f0442187708ec72d2c4038762910f2d2c403875d0a750bce17982ed145e2a245a84885806a196240ac8bb04a102260448814910708ac33547378e6e1cd45b148818d1e2d241588b46901f2d441e0880f04ad21fe5a68b0d0f8d21f62a18b6090230aac40841ff9aee07fc6bc487b8bc60af243ccec31dae3bb22b8cb4b0cf22f9434144b3969a0f042b884b2858f3334163487795de2d2a1bec07d0e3d0b7e1be803f05bd1e766bb879d1af121d60c6886090e701f421e842690df35dc0f98d78889f3b8c2278ee490c3095438f80370f31217e1a8837290bb36846d44859824a2d1a42bc2b105110d26448867086870d241a1824490970834107824490931a3c48f4847852e063414448459c62228c719448f9e1a123c78747518ea2195a421c36109420f4c3478b469033201440c4221844214ea41cc75d14ba28b23e3cb4d100e1f1a162cb51113e0b1241ac07f0cb920a667a8cf3027204fc12a48278cae09420e8c1d10a75207640e8b469043099418f481d8562045240cc80b16c5205e76d8ef0902b01dc32f48139c620bf47194811834a0a12407c89b0ca1200e7aa88019ed63dfa3ffc8c1156a24923fec6b30b320aec35a835108be0dca3fdc16902f21882270c29709c11fe645c88930ce11fde40482568feb202433a47f390121b4c33a47f1945e074451b47e98cfa0b2a3f3c1d9037a1a223f2cb5115121f8e44f81778caa05dc33347e195121f623efc54d0b71159e2b38540852b0a5415183ee8fbb181c0b9866a830f191c0c3853a8fb724fc49d8b628fb31d143b747d787a62d523a7c74f16991f563c78428818717142fa8b4c817f02fc06182448fa721443be884c8b97172c2b7891a8fa32abc5408a7c8f9f225c34f47cb96a2154c01e8362848f) (q (ReplayFast.packedGroup 6 0xa5c05b862905212d4e0b081c4969f2d045a38cdf02560d4a5a1c5f50c0d27d64fa8b41996e02ec65c4adf9b5636fc56f4b3f93a6043434b4b3d93f6249a56bc09715ad2cee3758e8a9673176c25f846917521a4a59bca89146d1ebe3d687af04a12cd628185ce93571e2c32b4199806206623fec44913561ff2599c03f007a1992384cb45024a1c22598ce930a3a3a52597c32b1baa37aa230c0bb091611844e14b2d878a0912595c09f04a901ce0398242965322645104b2788522f0c2154b2590f211d2195cac306550b8656182e086ab2b0c1aa46cd95861b3216ecac305b90c86561832086af2b0c1ab4b2384aa0fb417a840a9643023c21647fd8ffa095254fca9f0aca2d4258fcb1f1046201c1264b1f84ae208c404824c963b0f1458dc30b05c92c5e55a8a7c962710bc2168361081e2492580c053009e229448f4afd810a020c0e346f59eba2d541bb8f6b0dea180c2788f7e850b0aac14240cf819e012c32c437d881a102417a837c95f317542ec8ab6841700dc10589bc95ef176415e4af38c52236a384cb45006e1c22575c22f03b2095a574c053059d01862198061085122061ff82691311200e1e988810ee11b867398e8d0b021b6475a86e11d8e1b9476d8a391de21bc453088030c050fde5ab896107ed2b9e5ab896d0c912b8e01e88ee90bb37642fb860110b9105e2fa84171699254e5a3805101fd0a26144849f12a5236e46d8b8f10211e866bb87a11af12b8674989411d292b7e6eb8d9f0d3115562aa8a9f16a129ae4e989ca92fb3dcc7ba8a6b12f92b7657688ae95b7270c3e1899e81d7122c4e987ca810f2d341568249010e090a073c0e701d60d8a56cc99f13812b5e156824295a31ed43db825089fb3a4c27e8e94959f2d1c05b8b44935b12444d64ac98f5222a2563c3cb0c912b1628385db0c992b0e6fc82a11bed0b4e1698d651ad92b0675583cb1d5125f67b9897d1ee92afe55a8b5483771ce439f825682fb05f40dd8250957b141c2ca864c89031b6c0b1447988ee120423c8b60819b0324066840a809b06740264abb968a122401e85de8dfb28c45fe8a348df31be437e8250956f07c40f68b60955f29f45f78a72955718b40d28290804b2d1c250802495530c7c51e8662954f35442ff8d811b0621bc6b185e8954b031414b849f893e0a22551cb130c952a8658687a915de2b9254ccb190cd5248e000831f10962d5c4918b4c952b02ec1ff89c091ff0abc155867483fb3dec2d441f783ee07f41f646c792da27dc4e046c18d8e1b046e58dcd1b8636dc5d68db4914718a428085c490272bbc51747d587960f0c4e0477b93a625844e6423d945e08f4519477596ae19045fc864485ff1f643a2850717d22bfc51982ff1146095c3ba840c8ddf29045a684590e8a29143bd46ed8bea1f52247c48f0ddd160e2c186ee86df160c376432b86560dba18ec31d1b090b4e1698d868ddf23fc377437791fe3d5a1b8c37110260ddc73e4a4f86e239e2375c3711ced0dee783837a85430a845a246bb828a293a338c6bb0dd619c24c4c61d048a18344ee464f8996193c5aa48c992c22622183c30716a9210e4648b4c809b02d402647c5893a210a179c2f105e51ece31587c481871ec45ab87b30f46030a3a5c95f0e951c661a08718859b003416645e78a0e179a1f9c13b07e528760258a1c952724dc28e89410ff92a3e4b8876092fb144c4be44c189820f14178857a808b030402246cb8f4e1ae4365863c8eff1eb43aa877f0cad1dde3bb8b508e67257c39945ff8b4217fa542c2af10d20fba37bc6f7168923364668b4c94f32c2c3224a77913e2a2432a4a6d95e2190a534c7b10c81299e28082e494cb1d543234a63913e2d42530cf0506f5068e0d18a53809e1962528c5630579293e3a2875d146129363ac865694970fcc1284a3d898a131c122451f9696147c32344a3894611da1f9c131025a1e941f940bb81762d1208ecb4702362dec08e4a39891e1bb2516ce6b1ce5287605a818f112d284e5098a1d16c128ae2a9839b06cd28a655a873c92033bb423ac9011e0211d2100cd77040235e2123c2471699289e434884c944b007c00e88291689288e17e8a32944327ec4e04a1f95f2194a50ece9307763a5250ac8950ce1284e74a8e93076e28462f98b508d5f3a4c5e08e9486f31abc1bc45cd96ae171c5e385cc934f2d240d289a6941f1e2c5394a0d83922de40e34a0b93d22702194cb45199a02ec65c8328860f2ad418340f781ee2d12504c75f151628ba28fcbf10a3d281e06e8254940b2d346da86011b7e37524facb45199a0ca24f7c599100723fc40149e992d625bc12848df95de237a4f3c1af001a0d0401989da93cb00cc1b1487d8a9221f22fbcddb0bee36d46df49e3878e17d427b49e1851a2e3c14249df8e8a18ea4eec30f078a1c92468c96111a10db6176836c93b70914281865892471ea449149bf9b96208c6e649bd852e070a1b3cb5106ce2ecc1b249b796a2152c27d4209968a0bc40598708840f081c1048b60936b024c32f40b3816602d4122497d8a222d5412a8a6912f926b62428b608083034c0208254935323fc7aa49a78ade0b3a4d2c8531532194a4d1c099132d26865d98408933f1c1c3828250822f0be44ca4115822a2e3408b499d8916274c204499b8f7a2c3c5724997885e2ee421642fd85fa) (ReplayFast.packedGroup 6 0x2bfa608c0050375303e3cc81c90ac228ba606c9e107de030418f4c09822a2d1a215c42b168d08ae5aa88b5045619ba5e1c8b51785301e5aa8a5b116a19ba3b6c76d0a45045604b82b9022923c60a68147029623c2601c0550cb90a760f6829c97ff0ddc7b540e7893a0ccc073431980a60c624f8c81913e203d2298c7a50a61217e7498e9515c2217a5f1cd51169235944378be297f70a5c11947ab8a0616c2357cbad0d5e1eaa5fcc0c50b612e2e0188b4496ef3a1c5f7406196be01845c544bb956e1e62226c6eb097511167718ee5088a11345b04233807a2dda115c23304552fce6f7835494d32d4401e8a6897e336045d34bd98d7a2f625f7ce9d17592fb601e89bc97cf02ec4684be5854e06ea4e1c9d3133e270a180c3010e892f8e2f484b697bb00fc01e865497b31e9c45e42079dc63b9456e844d088a081a5ebc399065d2f560b8860697a71da452e875d100e19825e8c6a309752f3654f8522978b12dc6d543138a1e10a42078312935f12dc34c451787da145a3fecee31dca113c4d787fc971f227c59b4b799b5636d45028dbf171d230e7b38ec31ea23b5c4804517886610bc1868516900337ac195475b812e021a321ca610de226a47b58f7f0b32230a301c0970c210da61b48b508b230c3c172436986d62de41b445138b220b82288c6f11352200430144618a22144c12a4349956a231a0edcec51dae10fc776402b968a14bc2968abf16aa190c0ed802b13a60d2423080eb168e0f6405c84a1114111864e1870505b22802075c70113f61d6a015c1db0c862d545a2852f0a5a2d440158b4d08c22d1c5db80eb13862d2c5e2429d853a070a5e2c7a30e0a1ccc16c899f0a631dac5264519811a0472230c1db168a14bc1ab884480572d1428c852f0b862d445a481db0c8614c42fa8bc5108a2d1c04b82b90056076c55f873c80571f2c075803d08b611844e5802b02392f1629783568e33012c05a871897671be41288691059527363c2895c91732bfc3f048978b161a1a370c6e104891dce5788ac8805b00cc01640e787b211fc06284768057039c015442b812e0452015cb4706c227cc08d83b10056032c21540e781ce251a3adc9d313990b2644f8a8915fe28ba0edc64316aa2d1429385190a5e14c42968abf052e2d245e288b9169a2d1c0758bb3108e16c45428b4b03b6084c10c875b112e1dcc18f83a5028a0b941644bb3818a02ec5d942c996aa1d1416446a98d4e1aa23b9c9fb0ee52f2606280b7017628845a34bc58422236a329c85b0ca51dce2b787730d1e0f4c4a083c10b851dce12b8773116a170c5e1c93705252f063d287a704a129a65a8847f06c5190e3218a691695190e5ab8b4b15e2190c10986408c872d142968b5516962d5c5788643169a236c5a44a6996ae2bc45344b3996ae0f3c59c425d9b9609746e64bbd968e27fc36d863e95af2b5c5a64bb787b211fc3c34bb5855e27825cfcbeb173d2ece4fd89c8860f0c1c5aa4bb1863e17125d7c7e50fc12dae37889a916d5182e2d488c2895b05cc2b0866288bf12b4305845e95bb113c12a84499dc611247724a01951229fa4adc95b15b9192e500864a973f051c0a58ac296d73dac7a881fd9efe3d9c0fe88c296cb05140a48ac2913b22745b2422b84560a4a5a0c9410f892b0e5aa87450cde12c445a876904ad0c1e58a830695830a9412b46438f522c343214921973e095a477c15d11dd200e1e08802852724845ed8924851b0a4c151828c90bf24dc12b42c9881e2d5422a8beb0591117e15d845f10bd1b861d2857a8d6b1ad422f44bb958212ec37046f589761bd2301c4bb0c051aa656086a885bf2dac5a08ac305bd163e5a08b6b0b1d1b8e56086e2892b2b0424a42bf96820afa350cb4116d61a822becb4116d615f22fecb410bf916465a08b6b0b21240e5a08b6b12050d765a08b6b06b90d4e5a08352858f2d0416344b796d612da1eecb6b16820f72005cb6b0016366c6d9437595822dac5a08ac306e90aee25d82ba88bf12ec22f4bad95823aca5d4cb6b1b312e9e5b58d9697472b0475a4ba185b229fa5cfc8b50ee22f6c4904b9b93fe2e66348891a972f2d5c2e985eb0d252e56460866e8b8f2d5c3498ba90b8d1fde40387f6819f05743314035806a033a0b6c16d0cc50d5e5a8847f0f950c865b58ac116820c8435485f706ad230e25d86b711852e4e2b08a3097230bf42e14b8f9bae368434c4b8d953e070a5c5c44104a926065448b51153e2a2c4c04b8983ea07925bec9fb138901b60368b7c8d171a2c3f44b878d321a8e351832a970b00f45bd4b8396ae2bbc5344b81977616325bec36113ee10aa5bdc15d16ef157c0e04b73951629ea5b8c3cb12c2102a503ca8914e91d4e5358b5080d721a43d18752805701ac0158a06865b12941964b6f96a2157c2c64a6d96ae2584536480d8e5621d22fbc6af1cfd12ee25d8b551f8e2c647e444bb89762d320fbcdc50bed07d60fa81f701f907460ec81d084bb203412e8b4c8d07064c5a441cf8c8e073c3414b6d82ba1c825b5cd8d0426363a47acb4d1b6e370c47a4029805209525b4c9a91ed52d9e5ab84bf16ae17d425749e5891227925b2ca5b146d065e0ce81968d4b1a9417049b796a2095401c89b680eb02541e4807496bf10c45c5843296bb03140c68297119d2d6e5a2807d091203da5acc2ad0336)))) (q (q (ReplayFast.packedGroup 6 0x32b620788c1085912665ab87a9161a0f3208dcb470252126408d4cab80fe1022654c3dd1001329e5a68097048d03e603f88c50c8d02ce5a282ed05ea02cc12a83b101f125e63d88978994b258417c8c7c99472d1c0598245009603fa650cb51073227ec4e2848b1269229e21c830d114d327e38387050d3d327643683e699371d7c4094c99908a1e2c3c683fe8d3f09441ff869e992f2d140f5871f0762325603e80f6870f250c2b78191191e145c1f68387132e186c04a861c99271c8c1be4c738c3a31ca647c1eb191d32461ff8aa0991f05bc0f240938126197a4dac0b3143a26d41224b538ac21d7c0e348af95de25b4457486b90d60f9a4a2cb4d10d223324a1cb49032215bc5a948ef968e2d3404b82b918fe1c0a0e8c18703a2095a2aec48d0ab910062a688ee87f70fec20080f085af25144a182d68af713242bd4c8d968a01f4241813701e1322e5a2848900c5135e14b84d6991309141fc89a191f2294a203c9a1080d2fde2d08b491aca35b45fb4c879b5223d46e2885c811b007400b808d07da10ba5b9c9f31182246a0a8c15116e5321612888990ef1163e5a28b51007a018c3c943dd93ea16846b68bf11b560f742c78b4a990711f425146a3968e1d14180868f0c1115f62be86a28a332d1c0918518989f39a46274c8191761d820ffcb5707fe19020fccd771af22d240ff81f898ff2d340b7860680531e644a3802895cf2d5c5858ae698fb0f2c21c899498f70fb44ca4c79856e29fa63bc42f06c2246a363c6c7168d25264a48b5096a707bc02484b890f70fb43918b528abb157443d44ed89da153458b4c7196962bbc33c4a1f93aa287a4a2c819128a0b5a3dfc2af18e1092e434824a8bcb1c0403543e38f7e0f8a2a2c9610bc90e762a2839d0b8531d60b7825498e7013412247e38fc62d42282c6db16990dae1cd850506d52f865ab87b107ed279e2fc832c8c6718cc5f086208dd30694316854083f307e412a46439ce616047468b590db23b6c37186e90c8505ae0ad816b13cd31a64fd80d694cb1eb453241a9835231a2638c173059d2fde4378bf088572d1c02882b9085519ce339868517ee2d32637c67b04a104f62f88b6080d304f40344a5588b22952180ca5714b20c02636caff186931ae2a985b885b721a416d4119968e077408c47518ece1d42215cb47094e10aa634c1a10489319e24e847697432a245d046319b3e36a43188b4a98cb1c045be4c639baa0d52630ca9f14f92fae3378beb08a9264e5a68b15132526fe37589be98bf20bc5394c5d908229ca4b1c95f12c6316e16c8a728e9b1d345a6444d86aa1132623cb4d0f46311a5a7cb45199a2d3a62cc019002e006c4304c579d421b8a629cb4b0d42314a62ac5f31cd5314e30086a4908f03144234c5182f224e2531ca630ca9313e73f85f30d51220e6d48a04864f18ec44187e704ad0aee15d83268b97014c2e54c4d863e2b82555c34d08e60c7c555472b8e562182625c31f17f1305e36a86368d471a8c60b832a98930d541b84c4793f621a43a78c44896b1c0425a4c4587821dc4621c68f07a53106776837a95c302dc5704c3f952e295c51b44a38172128a0cdc19b154930f61b0877a9877293c74548bf93a622fa048c217012130e614f8af68dc314043704235846a18da61bc9fd1545266e576899a8bcb2bb44c24431969a2c6454c840f0bca0264218498f8bea263a61ac25118231d645174bd9863e0a5c1484bd5969a17d410a8bd48c6318c42c74bad910e1d8c15085df80fe177a5cfc94704a9225644a897a86af2d4419e835686e72bb44c2435186a20dca478cb55173e23c25b6ca05100106ee67a81bb19e52b8614b818d16d92b6e16385e8937f3a2c4adcea116b123560c688d48d4f2fbc5d68ae10d4e26fc35248bf92b62b6c45f876097a339a45d14ba99dba3bc25d1c5a70be62fba554cb0f15c90df6244837c93cf00540098aa88d9b004400789e686e31b341b842dd85ba0dc236bc6cd0dad0d6616e86d685770aec1ac435185760d42371cba30dc52e9e5d18ec896b32e8c763431d863a2ea2169c2d317510d566f883549687360c5d34b1996aa2c642fd8b4c9627265c58948a391462d5a4e6cab513992c765a18b4c93cb27945a8490384222d6235dc1490d7502d64b18bd8805b02d401647b985d22c720bec7b90ed6112a0b2c56102c9057e0af817c85c3240c17049938ed6264a414ccf519e6304441446998dd61a645e84993969a1b6c4c9430986120b9208cc3b1023100d619f803498432d543b58306806b063c01a464394723bc4321424b8f46213202fc24300be092a56fcdd50d45163e6108ade8657163c1954c339512227c51749c793a627dc4e34c31969a1dac3d28684985f27cc3ff4b9b91822e6a616cb4d119a18dc3b58c2b82aa0942614c5db0b99309e7ae8b551e8e13c428844b7896e18c2481cd9f120516264fb8899138d117e2cc858908bd3096198859098471c241f64b75838e2dd40e242d585aa2e9a553caa7174d2eb674f8bac81cf18ac0734b85852e06545c24c21982e375260fcb491aca21bc1904c1d91ca2212534cb510abe0a5c5348b8511c92f9667a8cf317ca20a260dc9cf13d6272a5b6c2b10521062e0c58b6c975f2bfc5d74c198e9e1f1c12b4bdf97be047a60bc6011b6d30565448a7a936b01e44da4c13981e) (q (ReplayFast.packedGroup 6 0xed45a880cc90630b043808b470c522d145a58841143a3134000899f0a611e7e15883c70c5212843cf88a08ecf091430680ce85832d2c5ab8707107e2d1414b8701168e20c44208aef170612641e689b907fe2d34526875908561d9c5248a470582061c555416183d605840e54ab9968e328c1228a7907612aae492807f07822aec5a84aa996a2154c01e80d2909324bc4244a6396a2274c5314a799692063c15c804b0c29171e1e786270b8d08be3af8a8b045d29be22e88e68a0b2d1c15782ab0a0a18da02ec05d048d29b655a8a72942b04bc09088cb956a232a237cb0b08de2fd4324493797de1a9c49b8e92940705cc4d34933926626224ddc84b11b526861a3868691a31e0c3bc48c5817620fc14748bf8a0e2b92408c0d901be101220bcb19082e12c2343c3cf1905002655c80088d072d141d88c9504a9162e02988a5123500265018008841308241098b4b0f461ec45b38b4c841308241e383cb17062d2a104c78516921a0c2a687c110220fb4537878d0f1608243c28b490d0615343e0881107da29bc538878d0f1622fc1ff8b570bb61a7408b8995091611f424480e104aa0bf432a8177062e1a1c2c58c65168e146418c83611962129c48d8227133d22fe1f687410d3a045c45680e108b622fa104c8c50d3a045c4ca848b08fa0bf45ee81bf02ba23441d8820891a331945a3413d8bd604f2462c5070bb607fa45fc51904a920463c286831692316414b47c182c207ac5ba46c98d721b2431e465f803a005c1e583ed132d173e0a58149025606ec5a34095899617042648629166a02544e98aed16aa25844c287c10b8216bc2df88d10d2e272c05d836111de2d2204acb55099617042648629017e2584408870f0b9e025416645ed948228ec48d44238cbe108c5a6876b10d217b204acaed130a02545a648118996132405f85c10b7e18a423e85cf08ee204438084a1168d20464688c3d08ed0c7618e8d7705a6241c6a88ba51af10c5e5a2803f062d0dae19a836a8f9331d45a4457d8afa2d2a3e0c961117d1e7e1a78aaa86570d7419543dd85b22eca1aec35d07b91e3e00889a08e8f258463e472986ba32a21b9c96106e51c5e4b68aa88b0b23142c246ed991e2d221cec335073905ae007816a85b70b6c5a3464f866a31aa319c55318c1180e2468c388bf721b461b446d96ae11b42e243d596ae1934605864081230f5404845df87c2086c05e80888abb0a7c2ae457b92e61f02292c3df0af512d63198b46809b0d2c026446f94f22d5a233c01b002e07e222ec021003a07e219fc78d05b21e2c0868a14804b00942388b49168a1d1a10ec9fd156600220d8caad0f3d009601281b1067e2d445aa834883630094425833916a22d541a441a18c062d1a075c10d01d5047655f8a72804b2d242388473069a0d3c08e834f069a11c42378473004a2d5c39487c90a0224cc5a2411d90962042066cab5140100961a7834d109600945a587b1115e2d52013caef169500965a58aef0f6211cc237846716920d1c19e8b5119c204740d0817108ba29b401285250996009c647861b170619345aa83ed00a626ec58485fb16062c3421983d3036210bc1268607125224b4497808f16562d1c58f80cd10ca01fc66c8853058506c65368b4b15de1ec4670826916920d1c19e8b510e2e267c239846f08ce06840b8845d0362055c29284cb004e323c30d864d07da014c2fd878f085d00965a48aef0f6209a40ab818b16aa15840ac86fd14ae296c52c821d13760ffc0d8802510da1a4443283d319b224bc42981d0804b2d1c012809707da263c2178b190c9908765a48b5503162bbc0ab85610dfa29743d88979043a2bbc5a4817117062c744c28b54843b2c2451d8b4713f6311425a81b1030e08743b241b195de09a45a48717133e06840b8856102b205745aa86fd14b629740d88aef0f62103c5208b5f12f20f341f683ff0dda1a4401241b1956a158457787b1124a246c49783c100a62c7c0e8864f03ce31c415081b10bbd29b65a482aa93371a8c37e464f830605fc638424f956a2e8208ec96113a612d45a38097057204740128b4b12c205c43d88a6d049e090c033864f02ae027412a850f13351c5e38b8a8e99c311cc3878933168929b658c85f514d9336e2fc85ef156d0f6e1f68b5e81ef2d2c3aa8ad107b501de5a2812300ee03da66cc41109aa0f4a012cb47012e00925e8caef0fb115de58c85768c772f445a844ad946a12b431d4073810201ca66bc16304ad2cae0f2802716550b9e1738b1a9857141c17987591695065e5a88553007a122427d8335128e259c17681968c173dec7d9860a833718b40cd41fd9e8e07f20dcc1b91855335617e840483fb3d440fe4cd38f622bbc32641fd96aa3d7427881fc99a30bb42024ccf80920fa2665c2fd0ca11bde09186f697372ad45cd4cc98aa60d9a63ac4b903ca012463a4cc7956a2aba013c1e5004e0b3a662c70113f6035a661cab514e52e763df81df973a077a660c173059d32fe544803d16a132f62a98bec91c72d5c4b688e294cf299c122409180f202422c2c07f0b0932ee4348ab9186d00e62448039164532e63af8aef146932de5a688190f461d3265ac3c505da102a659cab5155d10a600a8011074a17d421445c78a0e2bbc2e34cb186c212844e248bd912625ea3e0c7c1117932be10982110799) (ReplayFast.packedGroup 6 0x134c34f469982e21c840d981e487731a3c41f414b968a031405b8b4713ee02ec4e0814b169a0ee4141827d12da0b8a345c68b0fc1192e65f8a9f0c962d422deca8916a22a2424483d1067604b204fc03b03de070a04ec09d013e071a237c46f16ad06265c98987146e2a7c0df414b82962ad45aa414b84fa0a0c1dc8b0f02962d54460866e82972d540a5827d05060ee458786990b7a02ec52d8189016e2d120c4cb4710d21b6c33a8b470db621a40c4474782d224920a5c6990e8e2d544578b4a828f052c0a387e08e8f09f414183b916ae17d423641898f3a27dc0c48cd68d331e8c5a5466d8ed22d5452e866c8c972e041e845bd968a02dc5a380c5017616f44b68a208b7b0ee4141827d0b7a2ad45aa45bd88da2d5458c8a5d17290c2617483088b0f2e94128455780a605cc4d344c59136095a239c3330fcd11a616c812c88cb05cc5bf43d1953e32fc1b143b996960f441dc883d025a2d52226ca3717d228ca1e8c3b90f622d5c26584c90a062d121dccb450182031405b80bd07722d541e8812c88032a2453a43d1968e1e2c3c689e910890ee62808ae716a90d163c58530864f15542a987d916a1092e588886d1566192a10eccc11499060e59a8b56825b2ad45394037806e03145a240ad96322af201bc037168e02dc5a24037806e02b45ab84c5098e140c5a240ad825a2d52011c0ad00460912096c037168a030405e860d02b5033e1f68406814b2fd42264037806e2d1c05b8b44806f00dc06780a5025a2d4419a8abf155d04b601b8b51025a2e145a2412d806e2d4406780a50662140c5a240a5814a00dc5a880cf08e604b45aa815b0676140c5a2415b993229b2096c9fb0176033c23980a5138a122c4228971006e0a0413e826d04d20ffc5aa869111f62d4450a83d303061f341348b51198a0bec42283cb11f61df45138bb3169a2d1429c815b10e604b20c1c26916f614e41ee412d8a3a2432052c28304fa029207bc18301ea2d340b8824d0486207c412881b0132155c0b18464814b0c9c5ab4037819e11cc34c8283079600dc0618b4a806f2d2c13e8283043a22a401b8b55019e0a0413a80bb04da092c24589d113622d1405b8b47068a01fc06c80a5193a25c44b988510fa624744328587077204b407b43b994ca1d543bf83d3159616f433b81730d1e2ac423440a589da07040ae8503014a13b41e5887307721d1c27943458796092c24589b1168a02dc5a3821d10e609f414188a9006e2d540678281017609b42138439068a161c1348503014a0f442768b4712e225cc55a8849077221443be8755030e100234cc845159d11a61158b1e88031d443b843b987721f045a443b990c22d221a2c91d09da20345a4424b8176104c5a380b7168908766628b47016e2d1201bc037168e02dc5a2403793f62d54067802305060a0413e8275017609b44e089c501ae0f2c24589d113b22d1405b80bd168e00dc4e08699077222043e6878313820ee45df89891102289c3bc8469169900de5a580c31152134c4b8803705b20874427824a806f02f4011828104fa09b41a289890a9a1d9c2008afd01b200dc475421d94ea06c454f821d16922d8c3cb83e4915330a45ab424b849621345a6886510da2d240c58ccf13120f940d88b628f9b21445a5469995222b02234c0530c350ee65ab83c708d10c9e1e383b8819f033c5a380b7168905b61aa8698819f0a0c13e80cf16ae176c2e640cf819e2d1209cc5070bb60f52067c0cf017603145be884519320f2c4b9897116aa2ad453f871d11d223641ee829304d2103c3928502819f05b4140827d168a030406280bd19c62d2c4ee8245019e33945a68b55161a21a40b982690f62087405d8689100a0c9c3c6820907fe2a540d8813913090c9e43487b116aa2c340b986890e9e09a451387cd11520ffc3458abf064d33960c58b48827327b42de40f1827201f40784ce3968a1c765a88489007a1c72667c5db078e333a670c54b0ade1502667c5f50ba132a65a481ef199d326e0f5879894cb29945a542eb85d62c6a0b6c16d16890c0e432830282db031405b8cc5168d056e0ad816c8fcf231c5a8476f8bb61a722a7c7f510921dbc3f384b30a9d26f612a871f006e26f23cbc5db0f2e21cc3954c95830218240bc82569927324c0e14c8f85360a4263ecb4d02e22c7263ac2fd05f61d145184c718bee2fba49bce8717de24dc74a4c6b867a21125dacf6b03f9190e75d843f0c85270e44c89c48b2328f412283a505de1642442c10d138506760ce8341110926665a3870113f606024a2c945176a23324c8c6d313322642490c74f0f8e12cc4904c65969a311c43487c698c30304019878e96ff2d240f28b7f03cd2b063c28a748f3b2d1c36d89f710d21c0431f41f98f3a2b040fc4a278f7a289a61ec31f0ba12fae5f58b54910708445a58d9f11050af614d82bc96b72d140918b5a987306345f64c0796aa2ad46034c37887210b2476c47d11d9302e10c80ce961f2c64587846c97eb2d2c6cf8b86974b27a445e4b87969a36d43008b8696cf0f1c3204b3595de0f52341c47d0d0503fe02380fe85830b045aa4aed867a1ba2555cab7038d291e54e8c9a9063001438f42c181760b04314883104221c6c5a249b98ad215b45b048a18c3a16e241fc92f07a520c65a682c10c5221043808b47168a2b8410c821b1062))) (q (q (ReplayFast.packedGroup 6 0x8c600805b169a1ef45868b49050602ec06080c5017a089c5a8826c84eb0f1c56342279382134c1138ba084db21dc572864d044e25cc16c8a7303f3140432741b3868e11ca02dcb5500b628a20cbc7a103f1056e1e183da80b7016c05b8b44807707bc01d850c8297134c62d405b80b603145a2405b80b62d1207bcb51017a140c1da80af85da1f2a02dc0bd16aa01ac5a3815b004630040048b49081e052c140827d04ea02ec1368cc5138a288464c8a0114fe122c1e58b510aaa2a1c65f8981197a251c2b0872303de0df443b8b4b0f6202b40d9807f00b619e432381970f2620ac07b83b480d72d54011827d01762d5c5a280c1018a02dc05e83290bea01ac05783c7114502be5a380af108901ae4fa827d05020a0c0118b4916aa2d1406080c5016e02f45fb832914522f8c5ab8c01168e3ed4278826d00d62d5c2fa83c7114501ae1a48b51023a2114319803d00d60b8a194c02316aa2d1405b80c5017a0304141827d01762d1c5a68869117622d45ab8845078e02bc28088a316322d2c06183451832058c34786d5127205d41ee40af968e32ec45d8c01025a316c53e8c5f107a1b540bd8a87058602bc07a8b4a83fb113c22487fd0e3e00ec50681c30ac22f320d9c3ed16422c8a057c911121e0cac31b402380462d52052cb191831027604e8afd0499009e047865e8047008c5a380b71689008e01380a5156a2d5c140826d16920ca446380af16a22d1453e8633130230e401381fd014a2d5c19488c716a200f405e80c1017601c40d982450046029c1b1848b16f90ca626584c90a062d1212ec765138907f60628b4482d31d145f5411d956a29f2035c9471cd60ca42d082d3001636bc36088f50dae00f46db80c1017a14047c3814b1eba3be476780371e8e0a0c14080bb04da2a7c4c08bed138a035c03881ef09163aec5a5802315ba1e4c12e806a815f2a2c20a40a5804e02940fe8b19161a28ec5a280c5015e2a3c2698ba0815f05a45a68b49050209d42a78b51007a031408e8b4d015e023c1bf863306cd02be5a88489029609d40398503015e029c4cb839f07d908fe11f873506010cae41b8a7283fb009c0528ab504ea02ec3358b450182031405e89c109a625c416c8a7302d214044e0897112e60b640b98b4914fe29cc50b8557134e19340288833107a27043e181810c120ffc3a28175059502960528ab5088505b61f682f517ad047605d85371382134c4b882d902390296013816d156a05cc140827d04ea2d1406280b7168e2fac5a683e7049a14ac0fe8837014a149c0ad40a59656074405241fd968e05cc05d863700a60b3c293815a83a32a2453f40a5818a02f40608027050209b45a88169014a0e640e88a7b0a360bd42e141d1953e26042e18071014e09120b6c027163216bc6698b4a804f009c5a440a5866a29ca035cd9f0c6205b2013c0271cd62d443b883291df207440a58ecf006e3d1c14180bb01ae27040358ebb014a134c4b882d90c9e29b45aa40a58b420b4c0058d9f1b5a1b046da8dc316962d343008dd90dae10fc7da8b551eba13c45148aa70c9e36a45f18f87014901ae14180bb13822d4413e877909a625c416c864f157e29ca013c14b087e1dc419485a105a6002c77c81d11d9e00dc7a3828304fa02ec4378387169a36d40358771017627044b98387169a1ef401b8a8f03a20b645038b45018202dc05e8b4716aa21a45868027169a2c3454482fd16962bbc3fa868b1869009e2ee8245169609a401387f50d162a52035cb571f6a173423683c70a0e2c645aa8f5d1696367c27880c30c0236b43628dc31bb219b406b8b45199a051c75d80b71aca2fdc5a38cdd1b5221a43fa806b0376281427e8d510656144c1aa8e7506e2293c2c086dd0dc62d643728edb14723bc43788a611352309c7b58f8703fa193c23a8e69174621e21c3c77103a20a0c13e8779151e0e1c5778b4a870f2d2c13e82830ef21ec4321838704fa0a0c3bc8b550f6202ec4e0897307ca334c58489c505b22e844e889d9168a2ab42158b630607213c18143878506052c05d827d0ef21f542e885d50bb209d42ba89e7138225cc14082d9140e2d1406080bd0a9e32a41c3851707da16e45dc8497085a1a645338ab7011e140c17487c88ef32d5c1d58bc708d91dc60628b448ecf19b45aa4755861e1cba321cb190bea19322a7c16f03d62dfa0e8c1d1018a2d121f3cb4d011e090c5a58b190bea334a11dc561037d07460a5854f04ea09f41408283006e3d1c7678ef9065202ec06b89c1138a122c3218b5502d3134c05d89c112e20b644e2827d16962ad4492823b0f622ad453f8a81150e249448d816907ce2bbc3d88a81150e2ad458c8cd3180e19bc2fa8a5914362d340e8886b0ea90f9e1f38aef0f622a1c55a8925123605a4446886b17d6116450d884f03a10f9e3b38aef0f62296c52c8a1b03a220ac42783e711e51d9e221866f02e6115c56b884f06062d1a3aac84f16c5190e7358b510b420b4c0058fb505c611b45a68db51696367c5aa8f5d0c0236b42788a29156a2a643628dc3154e2f8c48d892517d605cc42e863316f22fd402981690e8a0b3c0f386d706aa293c15281eb0c86147438f8f870a5e24d22a7c0bb138200dc141827d15122d1405b8b4716aa2ad40668837107a32642e682e308da141c58c854f1695029650280a48ea3) (ReplayFast.packedGroup 6 0x16421aec35d0af90eb62fa83ac877f22d41df44c7868e192a255c9610ee510962128b48895325b42dc4487956a29ea235c6fb0aad0f4654483d0804f25b4013445b99a62d5a22ac6f71689112e57d89a4888b131c605443985621412214c21311890cde19b8c60883b25b432f441b9632329a089c2af0132044c31c4299890e0a620b6c30d02d90e761ce8b508763256444a416b833e05aa18ec9fb00450b764b588bc83ef07dc20d87851bc6359418e89f517ee0ec46d782dd17e6367c643441b87b639ac0fb8a9114fe2ad45aa41f79aca0c7416a83b103ee31244fa8be30c6107de16a8d65063a07dc4fa8be2822b128408a40c985fa03221f5cbf305b90f6e1ed8d6506390f6e0058d9f1b5a1b0436b8c8713ea2fda1e2c2c70b4107de6d78dab03ed0ca65a68db50c020ca21d8c00b1b5e1b020b0c55f02c1081e5a38cdf02560afa102c3c50ea9080e1038203040a11121d6cb190c990ab65ef8920842f26e437441ab989e2d420d0ce7f1d0e1aba098c41116c62ac4492412396920abc0b98b9c822f25ec4cf4007800e1c045a340c99512204a04ac7130e22246a049c7c1076101ee21c811680372d44328860505fa2552003c00716962bbc4c2894d0689001e5a4800700361c1c03d80c9169a17d463e809718fe0ae405d8701168a046c31483c70122328c12281a910b21c64308804b07da2d442548cad151e1f7420d83eb15f2174404a8093169503265a685f50c0e05cc3838001133e106c5a58759135501ee5a6801b00f6267c3828b4b168a2ad416c8a7f019212ac0d58aef05e616f2064c7270e322d440e84093812e17d43bf83b1115e032203dcb450e0204ec000897100f61c9a00dcb4d0bea001c55a8b490572024c1e387010e0a29cc4658b45107600044b888bb012222fc33887dd0036085455c4093800e23245a54007800e2d12015cb4d168e025c15683db0e05001e3808b4701262c345a68007161a31f45a4400781221c045a38ad3000e267c000802b048a2d2438c8b511901024e5868b4d0056001c3808ad3133e00043938b4900f7267c5a3871916a23202015c007161a2d343808b4715a602ec03d8215042e267c38380010e4e2d240d0842b0572328c1b084a108b62ad409189cb0ea222ec58b867111c2249454f8b5114f200c4015407b800e2c343808b471632267c5a48607156a05cc64f88bb162e115450c402b8a3a1632003c02b000e1d645a5402b8f16330a003cb0d169a1c045a38ad5159a02ec5a482b9000e085c1f08093075a2d2c0b9807b105a195a003cb0b0e022c345a68b4901762d1c003842903220ae43148269027604c404b8ad315aa2b3458c841d049e26ac5a881731486154c1da803d163a13445188541053a168c17e856d0ad200ac14f83e6883b2d345a38b490572025c2e084c90b3e16fc280846b15721074064801a88532b54566844b0eae290c5458a34883b2d1c0d087190ea5001e05d8b19161a2c2c56987010f1609a45a68b47012e1ef4314854d078e13dc301809108522ad453f87830a5e14fc1da870f16a227343248a8d0f1e0d8425489cb083a274446c805308ae2c4c00380fd0f2e2d223c1cb4716162c345a68629078e2c6427b8429156a2b4c3c58a7f0e3a27343c783610942272c46c892514921e0a3dec78b19851e5e0f884b88f1f15345a3809716920ae40c887c10e051d4e1b087528f072d2c255446b968e1284477437393b2271211fc23f08b107661b98b54837b06f40ec846a8eff0f1c63d47799d9e21e23b8c2f50aa62e7a3adcbb116ad1d1e5a5895112d11be65778bd104ae2ff435d405b8f46213c02d46f58e8e246a36ecb4d0f4621a43a746af8d5e2fba36cc62913c51b264ef8b548d4f25c46404429809a10a214fc491053e29422e5c48919a1079e5308ecf0b062c9437a41e59692079c2e581e48d331f6c20883668cdb0cd40d28ce0884b0144212464b8c5a252a324caad150629fa0efc1df059d18de7ae86f11769182628185e9848a1874018878e8bbb29dc5a845c396a200f42a9847f067a034a2dcc3cb08722d7a2d7caeb0a4516ae58c85ab0c9105a60b48b5488d304bc09084688b0327ec47d455792e61b222aac50715de1732227c023168a02dc4fd8b4683fb3b8c772844f15ba260c00181fc8a9f2c6428a406d969a023c03682488a57153c5a4442988521c9a14cc2990c26158c57b45178db21b742fb8e8a8a1b367c64343f593ea2a9c5f183f485d30ba400d44fd93f622ec48d4429894e025c187842889d70c2c58d80d50d3513964fa85e889a713942758b7488a701f42298483081500864f688188037008400d8c7a88e7226c52d844c88db378c4418800889335b45f84443968e1be460b8250882b0434535435586aa220a064c0c9186d0fd65a58d9f0c622e1c10843e781fa26521edc75b169901065a88b45007a1224645804085cb0cec172434196a20d044f2439f95de190a1ccc96507b21a5a0b6c021003605b21c3c21111a900a632d8063005109b62d3826c83d32adc0f4432b8dc23e1a194cdc31bb10b8e544864a850339fc2f98b7684db31c435342278ac20e8a035c497086e2d7a011c0231689016e431884c8047008c5aa82271176300445a806b00b62d343de8b0d0176031405b84d3169a2d1c4348b6507ea2b0c3478c9507a5089e5a28b5500d6)) (q (ReplayFast.packedGroup 6 0x155c5a686010ad20c5c0058db50d8a15b428683710a2e125473f8c3b09e221bc767843f0dca04b438c81930be61c140668d6512b63ed410485131db63d1c73a8ef114723a1c5308bef13521de423a863683cf2d4473488c70e5a17cc38280cd1ce61d447678fb504123a1c76d843f0dca3d1c5f78ef114721de45308475135218da0c9c21904d60e3a096cecf1452354475d83450c0239fc7c3834908d239ac6488d651ce61d447da85131d0e3b6c357870d03cd03ae4f98469025a282c4204065969a016c5aa8345168a03ac5a68345156a01945a6868f0d22170a032cb470172014c5a68ab50c6600f423f83450e662d1c0c9868d04a201942508099103903ae5a880eb029d016e5aa8345156a02941098b45198a1aec0a787330c6600f44cf80d7121627ac4fc8355067e016c22c8bea86ab1af4032823b0fda1fac4028a54862f15b42868354831f29847da851081e303c45a2414f96a22a2444f89d30cce24145a88a8914c6053c44f89d30e7a0c5a016c18f00591aee4298a87143d170e47887f710d21e8c36e874d02d21b5440a423389e608ca0c9caff0f462eb447887f704ae1b0c11d40a5814a2d143478b4715c1034e3d88b510c66064c1b1836501a60bf435d40a5968a02945a38ae0814b02945a28bdb09890d5e0c88b510c6600f41ab833d0b860bf428286bb8d762f0c12b82a50e3e1d1a2f2cb51007a122417d871d17762dba052cb450fce2d345aa8b45014a2d4401e86dd0bca063414b8ab511e218cc12b87dd03851f9e5a38ae08fbb07cc5e947db9156058a052cb55069202923e6cab517411f263998ab5068a2e840908884814b2d14052819105a11316011871a814b2d14052868f168e2b82052c4c5097e132c26483c7168a1f245aa8a8901491f265a3853713691cb655a872d03a113165a68b550aaa1314353898512e6093a262c555168a22a42628b550dba1f82262cb4715c104965a687a30da6202409241878a0e28bc4438187098915f64f4857c814b2d3436e87a310d202923d7c7af05b20944155821c8e0b1f241a28121192118c638286308e5b27cc0aa878b13d21fe456c4655868e320a1a7c34f0e5903ae34880ea86331cdc31f43178fc6195418c8897062d113e352826c822b04545a342d185560a5c22782110521094e12982d08d972d345868920817f11f405f834718cd15f63658250896f12dc2be478384ae30643c186ba814b1f6423980a50dd119c66b686708f930d24066804705b11f0e02981f3097105260a281490fb110ee6db843a8f7f20f453947bd8daa1d323cbc3ff15de26123c7c7b1115d1e0e58c86e88ee7227c636475794ba11323aac44d0a0e335238bcaef0e2d1d4e24480790a1d1d46739825a88f739ac5a88e87126e2fbc53789ae88772f1421d419383260644536425b8b22096a068c33d08f603423a1caff182204321d7c3af12191c9e01e8b448e271d7437e4657876a1502206c2fb0bb61032287c2fb0bb610120a6c1450292053437c423b96962bfc1618571047619e2282ccc916a110ee6df857c883722ec37a4315800e1902189c54d0f810c1655a8b7284c70d844fd89f3131a143a033c70108fa122c5be405d80ce0172130c5eb0baa172209dc4bf0a0904be5a382b112a502863098c8e811b15343e0876e808f011c45d8a8f027604bc1ff87cf06ae2d12023cb490e26011c1558629034a08444f08b44808f04ec09783ff000e27041b08713169204cc4228b47060a17d404b869f0002320444783c7011a263c21d8b4b12f22c340238b51168e1c645a240478e4e0c4c20d8c7f062a0fb41318003008e208c32b80a104c11c4e5a6812f02760ffc5a58aa08793176c61e41c59d863b143548ebb13a639aa042c3c91659020e04280830389194e54e8afb13b2194a381cab3154519d605b88568bef1d0c5ab41238cea048c34245d182560afc338835515c116e65988a1089872d4419e871c84f7315c0da85b884b7256c2e881b58bee3a1a0d6c3370489003e00781ad04fe113c0da84c312662d120dac1b512662d120dac18b1691003e2608b45001e003422785e9169106b622781ad041e08344c4861d04f62d245c58a52835b06b403a8b44835b130422781ad04b618741228b490ade0aac0278a53036a0a4212dc4c303162d22124c08f0bde096c12441b5836a12e2143c2a110a20a1a0d7c137097900be0d7802e8db3084436c46f78c5212fc2a04673842608441fb8b4a872f1d7c57d8a9b145d049633a87bf0ce503fe5a3812501fd0376186839701ba2d7a2b4c5691686359427240698e3e01a412a41df83be2d222becd9f0afa2d2a375c9af1aca2b6a2becb2f0afa18046db89ae84770a8411d46e98a0e2bbc28a46e387da1022338c86f17e1197e43789ae8caf2d1c15c894e888f0f0c34e408b997a022c4c544418e3e11042238ab68c9715b447a4649913e274c333463193e625bc4e0461180ae300a163c2c71686359456d43eb801615b4360832907d5181e005856d0d8223d41f545ff95722d2215fc3c5057d17467518b588b7b3a8c5d345b99d461b8a2d0cea1174d145e52785168b23293c746458b8dd6145a2becdd710010b4e1698dac8adb0b4c6d7400b85a6002a2b4c9f50bfd155e4fa85a0858f0b1c2ff436b86d62d4229fc18d1379141619a8ce089ef013c2c544d187f2) (ReplayFast.packedGroup 6 0xd3e0d2856f06961bda1a6cab50412074219fc48b08fa104a19cce6916a239fc2f989be8667298443c8234863b18a405943178e9222b434e431593f62a741dc82fe860f33342fe43038f861e6a13ece730501097e66e8ccd06a5091e46988d9089908e622682fd0dc108d623a8b6a8463154430140e18132077a06dcbaf16a1024e1e38b470322153418985db00f6024c65182f10efe31640f780ff01c2036a057c09109120ed40578244844f0ed438e410d96a2043406641f995fe22743a2876c8383122c6584157848a14040ac8156836b0cdc268413f852e0f1c2ed807b10e9047667a8cf30b9e1cfc09f82fe823727b44e889c4820f3b3c0834069874e01a2084c361093a035a083c70d01523b6a05ccecf087e1b92054c5a1036a16f200fc01f003a005c5a280b90d050286050878516aa2ad453940a196aa07040548b5701420f1c1a48b51031a2ad45a287b3052e00f418e8cc5162e317c3df8633044e081a050cb5506922d4455a80a916ae2d1c31987bf18be2c5c0e08097031a084415585f5168a2b843d980b70236081c0508c390c3e04742b08ab7048e042412f81070d2a0f1c1be411d869204745a841c196aa07043c28cc2838306340e080a916ae2d341ec8b55156a1e8c5a280c5052e08c40e08b45018a0a5c0c68b55156a2d341a48a7d16a2081c65f83830ac207e2118c34918be29f45a88a9f040e32fc113c383044e0502103c297130107e657f8c5f0a3d07065aa81c10f0a330a0e0cb5503822d441a441c196aa07045a6402d831a0a5c01641c181522d5c08ecb45052e063455a8633007a07042b083c70f4607e408e8c5f0fa205045438507074614ec1c188051016135401141f9956a18cc3d1873312c61aec3e88c5d18b6306c4e086bd13f21c9c40c823a81a739fc61d80d2821b2d44544878d0f1604344428415010623f43b04183811e10f44cb417d866e12241e384d102d61dba0b0ca9f0f2502a65a280a916aa2ad450a8a0f15de060c3d887b303fd02a65aa8a15156a283c58b8a6d06922d4424487b115de064c0c18643193205f40b081ff168e0c5415c809717aa02444e0836104c62c9c2ff80a301520f420f3ccad18ed077e65b82350c71064e1e58b6683072d345aa816082fb29b4234878b07fd05861a284690f2d05565c68c0e82970a5c01e8160828300f4649412d8e621e62091c7b10605045601a8239132d03760a0814510bd036e201881101b61e6202acb4d1b6a180402a40cb804e06440098b57019625c44b982d914da2d52065c0131705009e02980d5168a019c00980cb004e014c08a8b5715de1ec409640278ade0d1c24e8b5715de1ec45c180eb075a0f2c06e80270e3e12e2069c95b18aa1d42065c05301aa2d1403381150d1e004c5a28b570f622bbc08a8b8312e225cc5aa88cb049e28a455a84c306ad019e00980d5168a019c065856f08562d5c3d8839f00a62e0c07583cb004e0aac57489430c2a0fb412a8997114e08dc26240cb80262d5c5c189710245019e0098b5701aa2d140298b55170625c44b980cb0d1e1a445ed814b15de28a455a8c9900ce28043d78a7f0a5e32fc4a480d282972ad40a540cb80262d5c5aa8b830f6203541cf8b4500a62d1c60482b906c21854065414f8916109a065c97312e20f2c3d888af168a28a455a82d91402052c53f8b51153e32fc24482971576027c0e1807d07da1c7c3b8869b01961632096c9190d2229cc3c581fe8247246448b814a81ab2d3400980d481d72d5c3d8818281ab2d54059cb57161a116a052c3c70bb613bc2a4849b0be20f9a041c64916a1020605a873304a101de5a686011b6a2f146df8adf1b3e26ba02dc49b156a2c64632405982fa1e5a01ac231046e077a009c0a504222d340098b55006a1b7455a89110d1e05a202bc9d90895004e02b8b47006a2d144d0801316a22d5477c872d1d9e33342ab80a5169a18044378b45040e2fc418b800b1b6a1b142b6850d06e2004c734858b029e3aec24a843f0dca2d1c5a88b551aca015c0958cdf068a13c451480cd1aa20fd40aa820900aa39cc3a88c911e8e18ec76d8fb514721de4778837b08ea26a431b405780262d441a48b5480ab367c2894013968a00f401a80a500a6063414b80130c9e0cd404084c9091218444ed401380262d545a68345156a11a434785c2805b0f1c244803d0abe103462c887a802700d45a28b4700260ccc5db4013814a2d345a28035168e00b401e8b55156a28a402d8633091203ac0c881f90c9e15bc009805900ae015403b859d080e101406a80b3192e020c4bb40eb968a122408e82e305da0c7a01ac0a5006a0842032c17f0cf100d65a68b55068a2ad40528b4500a60194075806516aa2d341a28ab5014a00d434786910b8500d65a28b47006a2edc19c831e81d72d4446380cd069e0554075868f0b8503ae5a28b4708fa0f3c3c3834d063d01960328ebb014a2d5451483f50aae2d343008d510ad20c5c0058db50d8a15b428683710a2e125455a8e7f09e22d1477c81e716aa2d341a28ab501d61a3c34885c281d7029413e8b47014a2d145aa8ab509123be45a683450426014c5ad88f1025a27cc4608b150e5a0c1c37a816902e61fdc36987f301d6048c15781910a5e0794554871e825b2d145a3812b16aa28a46a88cdf014a00f455a86331b3e019475d83f5199a))))) (q (q (q (ReplayFast.packedGroup 6 0x29fc59b817715661d92026cb5504ce2d4402b88690f46213453882d90bf6224c1668c3f01c1012e4fd83b907a6008c01cc6dd12062662011c7450e260f02007c7450fb21bf41938bfd16a620c43c1400996ae001405084c9179e2d1c5a28c4d0a6e2872002c00516aa28a2003c205035900165aa8005001e008c00389fb007201343d8804b170625c44b983e508b60014050864f001227ec2a98ab5041e08341da80cb05b21f5c48d812314fe29245438a4d0d3214e41ee404d898a2d1201cc00f000a0284003864f13f606942a98ab500461ec41608b4d016615144348b0d004e21fc13a83d3123622d464a80391689012e00289fb042213145a24037867a2bb429489b8800f008c0078b51000e2e0c4b98971049d001e0038005042227ec2628b44800f2d4405082c1000e2bbc5a6898512e225cc36e834505b21a2c3cb4023801e00145ab89fb004608442628b4480472d5c1e3800f000a028401b864f169a21a43d189fb034a009c55a891b116a247c160804d001e00dc025848b000e001405081a516ae009c3278553156a008c4fd891f188e235c46e8756804727ec011826b0432086c1da858e809b171458c87c7192a2b845a2404b969a21a43d180050142193c4fd81a516ae009c55a891b116a247c160804b169a21a400280a10c9e27ec0d28027156a246c45d840f05820d145be821904360ed4068872f1042110a025c5c516321f1c64a8ae1168900de5ab8005006e0f1c1d54037806e003c5a688690f461b745a88057014206940028b57004e0b04003804d168a3544483800b169a18046da86c51cd200dc66e82c70ada0ca436b8b511f6a2d5c007886f000e3d1c0508ecf1512012c24589d3199a3aec21f83c7098e367c77c8da91b7e318c2c584950dca28e47ae8e6916a213c47a38ecf023a35941ae85131ce618ec2c88107066501364fd8cbb078e0f4c35183c10eba1f1c2bb86fc809702840078b450582131c209404196a22a2410c821b0bd2149417e81770e8a113201bc00f16ae2d1405081a5000a0ac405b8ae104322d4410d89fb052e1b7401382c1000e0f1c01b848b0e1201042458c730c3a1ee464b842480830ee41e988d905fd00de4fd80b701421e7c4e2400f800a02840d28b47001e2bbc01b8041168a02dc38d8297120612244c58719041e08344258b830ac20ed40008973049e0bcc3e54041968e02845a88b4512062e0c35389730f9900de00787b1168e001405081a5169a02cc2a28b0d04ea00dc2a98b4500730a5c57085a3028100de0078b4d15de26144b889730f9a2d42007cb4701422d5c00789031689003e5ab8b470562001405081a5168a02dc14b8ae10432086c01b8553011632f438c83b5063e0e940078540806f00145a28b57014200dc01c8b4715c2086c10c80b7025e228409381290aa2151c09e4037968e00145a28b5715c202840d282b1016e086410d803700732d1c0028b451aa2241c66f82c70ada0ca45ab8ccd0ba221bc5a780771cd2002c36083710a2e39cc2c8827b0172001c7a38b510502041c1b780a1016e04ac14b8fb509e23b3c6b2805503561e7c0ed8ef91eba0dec11a4037968e15bc2538051009a31cc30e83a509d60462007c1d705ce25fa002cb55000a1d7c42880a10c522d5c57787b1006e190c0078b51050609fc13b826f063a2f845c183cb168a03e424485bb0cba017401c853b02de0932002cb5504fe09dc13780a1034a003c5a8855300b2027401d804b006e18a45ab8aef0f620a0c5a28075131632f4244803d0ac20104645838309f61dc41da853f0cf203cc0b88005163e27ec621405981420c745aa404b968e02843148b5715de1ec401b8643001e2d44141827f04de154c015804b15ae05c45a2803d071d012e050831d16a900de0508b4d063a2d52015c04b0339003e5aa80a10c522d5c5c1897112e61f32003cb550142001c36c8be1001e2d141a68258801f2d54050800704fe2d1403a83550142001c36c8b5717062bbc3d886430c2e188c13f826f168a0164050862d0db22d5c5c1897312e21df42c2875f001e015c01b83cb04fe116c5848b030f622f8418e8aef0c8609bc16087d3005627ec432811b123a016c098402b968e00ac04b80871846053c65840598db22d5c1e58075006e06941898c590a9a0b040c583ed00b2095417c8ca509d213cc2f08199038e091455b830b00c20394197405b9492209a003c00716a901661ab81c0800f2d1402d8b4d0a8a2bbc24c87a30326024c5a883a3011a035455a829715de2d3424c80070f46064c5868ac50a8a01ec01b80a1034a31945a381c10e12095418988d100b1024e24483a70059023602d8aef169a2d1401b80a10932001c3d181930a8a0e8c3368b510982069406a854d052e0d3c1a28c9104120f2418f8bd911a20b2c2f585f109f20a8c62c808d007e22cc42a405b8126028401b8b4516ae0e8c4548219043609ac1e3854d1142089c5a687a3034a016c5a3879f04e603fc244814b0f921dba049c0a1006e2d145ab83a31152086410d826b078e15344508227169a1e8c02d8b470f3e09cc514810d01250e9e2c2850e87472d34050862901662d521b0c17101090d5e4fd877b067e1f544394259806e028438d820f0e360834113424d84b2093215ec5490bc6123415e43558316089e1138b5083832d1c28c81c108a9) (q (ReplayFast.packedGroup 6 0x142708b4681e3067c10c89e0814330ec73980b91d0e28e45f786f1020e0282072c8c113e62642054c5a101ca02a2075cc5704f603962f98a2c81c3246c0dc866a81ab3b5c046ca611202123c5ff86f1015501a651c808c80930954024806881a3090439b83bc819721bc22440c380f20d4205fc4890a1d0026437800881671b9440b8a39031d02ae0448f7f01560d42050c08914c202841a840af9efe0aec055c59900f102864f78078811b205c04640919cfe1b7c62a858a811b1bc4530809116d20aec7bf8599011902761bb8f6c812f26a4379409393523db2005c00b0d8902467d986b2811b3ecc35a40899f6a1aca043cfb50d6d01e67da86b4802301fc31e400d802200340d48ab51602196203bc5db030d001e1fc8006802b148c00a4073932e079a01cc4b9007101c60068c1c80cf06340a540618f521c5a02ec3c704c1016e30b82bc80b3183c118402f869600ba02bc249169901563db846a80570cc41024027832a111200fc00d066d004e09a8252801f1bd4115825680130afc5f84005800a03ac00787b3000a007c00780eb0c562d54002802b01d6004c5a687a30db621a43a68027001e27dc02b8008804f092c55a89ff14fa2a1c07a401f801e2d1c00280eb003e015c315401f801e2d1c00f847d00562d545a68345000a0d2455a8b510c6600f402a8a730f1a11c44f48c2f06c60d9417e87cf1526009c2be405781d60f3c23e84a3157e06ca02ac00516aa230455a80eb002627cc48d40518fe22242026cb511cd209f2015c00f0056001431380ea804724bc011402b800a2d54028802b0992003c26583cf017e0132028c78f16ad01360658005060a2d52015c00516aa1e3c0028b551182003c5ab83cf018601340078b5700aa00ac5aa8b3900a22a2423985c70292004c0028b4704962d1c4ff8ab5124e24b4497892b07821b4425a8185039e214c11f8737160a15fa02ac04d16ae2d540098b47000a230455a89ff123501465a880050c9e2d540658304809b00140758005001e2d5400983cf0caa27cc4608ab5123500ae00780050056189c075402b969a003c002804d00a22d1c065802a80a30d1c34388e2809b00145a68b550166004c46089f3156a246a007c00f000a18c45aa82dd049d00e60f183e902e60abc466400f801e1e34002878b13d227cc4e08840801f003c5398ab516a900ae4fb8008801f003c5aa40278e0e27a408b400f800a1e3c5ab800f004e2d4438c833512ce0bb43148c4c804f00143c78b57168e27dc01380050f1e2d5c31480050f1e2d5c0c882d0804f2d340048629002500563aa8a34801f28a40c88005118227cc3c78b57001e00ac58a8039004e01445a88719007a064446082b9012202bc0b8821503ca00540ab81f317a614f402687fe80a32ad429683050ece301c37a8053024a095a026c3b30a0900e65a884890aa600f40c8800513e62d1c004879d0d2227a4635829701e21e4a015cb51000a1e3c5ab8b4d00561c645ea80ae8057003c0028b47108a2e6c4f440278322001446089f300ce2ad448d400f96a200143c78b5704d2003c38c80af18422d32007c7ad000a2d1c4c98191001e1e2c29683050556014c10e400f800a0644033830480132d1c38082da800b00145148b54800b003c0048b55000a02840d28be1168a0a5c0138075005600e4577845b009a12242a98cbd007a262c04587230ac201c40b283b502ce133c26680a706da32d44b3807d0dfa0dfc28e8a4114760a4a026c00916aa003c5c1897112e61f345a8403980ea0a5c16081a517960c4c62c860d033227ec19f84dd0faa1a72015cb45004e01d41558009001e02843d88b55000a06945a3809715de02cc1cf819300e600ac38c8cbd048a1c8c055842c805700245aa800f170625cc5a886a70f99009e5aa800f169a02ca007c005014200242e084c9099616fc2cf8629034a2d14281871b052e2d340ec800f0aa60502007c0090f62001405084c90996140c2e086290e362d545a68ae1168e21a443f84bf15de1b7458681a5052e0a4401385bf0b3e0b045a88057005617a404482cd00f2108c1f1800f0132044c3cb89fd13da19f465b8179152e006a015c9fb07a624a41e08c9512061b72004cb45000a02845ab8009169a08445e784c90996140c38d400980122d54514400981420b040d2800516ae2f3c5aa80270992132c004886900722d142818cbd03e62f4c01580a10aa62b8c2b081a5052e022c01e80050992132c2818869058212fc5e780e7066a0b440d68a530dba0f8410d8089189a14fc6508ab513f6015c02685fb133500ae4fd802b00972d5455a88f1192a0f4a015c02b189900e60048869014206940028b57179e2d540138b4500722d4400280a116ae12fc02b804b15ea00245aa8869168a013465d81a5179e009c4fd83d308220ee414b84c90996140c16087450782091c5e9822312721e7c4e2404d800a028425f8aff078e2fa428384c90996140c02b82c1034a2f3c01382d10bd21b74006821b059a2f6462686e907c60264089841f13fa077c1808995152e288a025cb4516a2002443480a1034a00145ab8bcf16aa12fc013804b168a0a5c00280a116ae13242658503097e2d44004886905821e8c0d28bcf16aa009c16885e90dba003413383e104360224626800f009a213c41785310fd209444498b511512) (ReplayFast.packedGroup 6 0x2db43a88e730dce28e4378808906a201e42cc8f7f16d229845d48ec3089e0c1c4d7402196a20e6c244839d06d624340b780fd092e038c25e401185620abc0438a8b0ebe28d452c8a57045e2d340bf83f30ca6244c44c801105620abc5a686d50f4e019401088fe8023094415b8c8514f61a2c029856f0d9e04c401c89ed01a21162004c00315161d7c5aa80f3169a003c0bf83f3078e084c10c821b02a23aec002814b1b3e0b4c1948db5169a18040058de317e60dc410d800f0432001c734858b092a2d540018a8b16a211cc0978ef9042613c47a383c7087e03cc2c98f5d002202dc138850319ba0004174811d17ca065c76786e514721bc4666800908da1d44739881714c22da47bf81171ef63d9c7a889011dae3b0c31d86a5135e35942fe4011800a003c0018b551b3e086c10c80070242021c2c985f116323aec0a582d3065236d45a686010016378c5f983711cd2162c24a8a8b16a211cc09782130ebe3d1c02e8295002218742b78541026a001414a8b4d078e03cc36788090e9e210c47f8a8502e60a8414d8b7f058607d4081807f1162102209ac3c7026a10dc27f4135932a0bf451983950e8900467ae85930be23be41098b5509e20fcc1e3843f000a052c07985330f12004476786e514721bc409a8d7908ce11743d082010f220fb43fb88b119560b0a0a8c007025e17245a8850712260c8c32986fd11320bf452b8a5902ca021c0c380c10dc214cc15b86d503221d1434081510e9a15c4433811902f61d944f689c88323202435c8570830f2d443298a8b169a05fc0c587450d0203e40a886d502f105fe43889fd0e0505e65a681870e9905460a88b5082cb2d443298a8b169a2acc51d8a3f10861d1434080f90daa1a140a8c80505ae1d943024121956a2d5208ecb19169a0fcc36d801102421e2408e4135887e3aec7c3808906a201e42cc8f7f16d2298440b875108da35942244123947e210a06ac50912fa22c443940118db610840088586814b3b3c761810701a9000e5aa800f115210d458c82190426176c0798ab5010e0294138850313ba0bc41c6838b03ba0b3c3bf81730006210c36440a5800a003c5aa8ab5010e22a40ab8b510436086414a88c70aea18742a085670149021e0d28150801f2d5455a800f0c522aba007cb55156a2d341e38005029603cc4fd81350ebe003c5a883b9024602ec06280c11df205947a3843f1d76367c16983291b6a2d34300800b1bc62fcc1b88091092a0ce43738a3915162d4423989fb07721fdc3af8ab5078e084c18f800102f200044fd8b51077213c455a8b4d07e60f1c21f8ebb1632164c5618f5d05d21bc40cb8d65089211b40268ec3175229845b48f7f010e16a47bd8f671ea2240476b8ecf173615f20bcc5c90a0e1f8433c86b9056e29fa0b2c5cd0b8a06444898b19055e030c4904123800a05e45a68b55026a2a2c0078b5108e603cc4fd83b90fee1d7c1e3821302ca084c5a68b551516003c5a880f313f60ee455a8b191586048c0c541658b92141c48987e1052e062c0d2816482f30a5c145400f826a2a2c3af8b5501e627ec0028ab5169a0f1c00780bb016e05e40608a8b13f62ad45a683c704260c7c00082ed02fe0bb424483c70b26078420c82e5198d05fe2e48507045e331c5e48a7f05ca0adc207817b0dea1fdc2b841798b8a155458c8a3516ca064415787030096063c347885b158605fc28f400f800a065409a8a8b0ebe2d5407989fb156a0f1c10982190436067410d8219026a2a2c3af8b5501e627ec55a8b4d07e60f1c58c859316ca331c09183b5002a2b0c007868f0836103c1e988990e5e05e449c8719063d06762e48507141228d417e8a5d198e048c1da818b188a259a0cac2970515064666381a513c1063e52c8a5702621a8a0c5cb4d0e9e061e14b8a8482cb2a2c55a8b4d090e054415b8a850f7900561098489169a0f1c07988090e9e210c54282a1058601fc2e58015063e291427b86cc826b0f1c2ed807b16aa2ad40798005086a2c6411581970be222a410d821904263d744fd8ebb0296367c16983291b6a2d34300800b1bc62fcc1b88091092a017421f84f116ca04d477c8165000a017421a88a90432086c5aa8a8b078e122417d840d086e106458b81230a96016c1da82e50a8226e4281829482cb2d4419c83b9188a1b9c4908843055e05cc6b2844908da01347618ba914c2160c378818704f2140c17889950842106476787251dae24045ff8f7f010e05942cc418796aa00144548b51042603cc55a8435163227ec1dc8921055e135a0b2cf8700b614bc5c44135951617c45aa83c7000a031423e8b1702461c3c02d82950a52059410b4009826a00220c2c497086505de159832c82df03f4458840a82cf255c4e341658a8621f4249847882af086c10c81b4829f2394294413391561fea008c6fb026627a42c480111339052e1e2813589c23372032cb4d00ca06f466b41318d9e0c62097c34312950196404806481f30fcc15b80f882572d343b4811f04262512094c4c90c11049e5a680bb11322a143b588cc824b18ac5fc4123834a069c53a411d969a321407c80530fee1a145018abf18290466433887116c5045e2d48086822718743ef410d8dfe2452061c7a70f4a2f0415b86911909021e04380c281ff27fc37f8691087103e644c8c6e81eb11fc472847681e7))) (q (ReplayFast.packedGroup 6 0xe1c5aa80f3001e03144fd80bb077200645aa80f3000a003c4fd83b9052e0e1c5a6818d1632030c2d987a913c20abc55a89208033032c19f801901820f1c14b818d0bb601ec1e4812d05e2204200cc6a715de2d343d48b0d13f60ee455a89c50fc216040668019108603843488a45048e0f4a065c005018a3be475d8de30296000c6a884e119ba0b1c2b68297070e0ca45f983eb012212545a686011b6a3d745aa83c7087e21bc21a85c501863d1c6cf83f5162a13c40698ecf0dce205c51c8a611aca1bc45b48adb1efe26bc08b86a51ef639d40d088c28187001406280bb1df23aec6f1814b000635442708cdd058e15b414b838706522fcc1f58091092a3d745aa843f10de03cc6cf8da916da034c37380bf1e8e13c451c86f109e20b1c6d48b6d169a18046da8f5d156a301c56187f70d9e30c46b28adb135e1a9473a81a11d862ea45308b691efe045c7bd8f671ea2240476b8ecf17360b742be40bf81820f1c14b818d18b2176c454831f05e2021e4088c9b0efd003e0028297070e2d345aa818d01e60a2c54289fb04261d3c1dc8087000a0a5c1c3828b16aa03cc5a6818d150a27ec1dc800e810f021c55a86ca810f2d541e384350d26141c3f04077969a18046da86ad0d521bac35240658232063a02aca9f0071012e62c84d30efd011e281832480870634003802b003e02f41924039878e063414b81410ab600f414c829509ae0acc1f380fd05fa0df46074037878e0a5c0c6829902820d7c2ad83e68067049c0b1400d877200346224019969a2c343678055101230c4128401181661084767400f84262c6455a892080070014001821115e632cc5aa400380062d545a680110956003a008cb55169a000c079875f15fe2a2c35f80b5056e2ad453f400f969a2d5400180f3002200640d286290276003c5a8402f93ee1202010c497035d006e5a686db162a04aa00ccb55156a2aba00acb1501c90046001801112be2f2400280190c5206940798b55169a2ad400180b5001e2d4400a801109fa014c36683248023001400c84bf01e62d540018b4d001e2d442a58629034a0fcc55a80b5002a00444f082a30b9a175c2e9801b113231a200dc629018a0f6423f80368023086410d83b5002100564fd84bf156a00041ef82ef002a0b9200ccb55156a2aba00aca4b081e2e62008c21b04320c7c47c8265006609444ed805309f9003e05a874b056e0434525400d855a2d32001c005000608445798b55156a2aba001c003169a003a004c57302ed000e004800d000a2d5401c80030992132c55a80870f5500365aa8ab5155d00265aa800900722ad4001808715162d341f983c701e6084c10c821b0b3a003429b856f0992140428181ad04ca013c01781a316a200443a780151176224c1ca8168801b00345aa40158e9e00fc5a889fb169a001444c82510daa114440783c102c6006c076867480230f1c1578a8503ba03b407786e2801b2ad4557400996aa000c0028ab5010e00e4004800d0992132c3d5400d96aa2a2c58b400b93f62ad40a2841b0d1e2264025400980162d445aa800901e62d340bf8a8b0ebe2ad400182190436004429b84c90a361404281834100661b3417e800d06ce13dc1cb8a33047a24ec49f894102321bba008cb5515162c5a005c00516aa002401c8ab50006021c07989fb169a05fc545875f078e0ee432980211d7617cc73f800502962d343008db50016378c5aa8009007200645a68b5500122a2c00180f313f60ee43298005156a021c0bf875f078e00842448b55156a0024001808715161d7c1e380f30436167400885370a021b340608033001a13dc02188d7062a28cc5208014802300445aa40199cd20d6436f84951516000c23980f313f60ee43fb8ab5010e13c47a3843f0426086410d8d9f05a60ca45f983390dce011c29b84c90a023d74281801911163b3c40b836f0de201941e3847d03160c52032cef914c22da47bf81171ef63d9c7a889011dae3b0c026846d1aca032a023cb5515162c5a01cc629198d00864f082af0042132426585270a060a1c02380c31176244c27e8893124a05a45f5851500a608f4495892d0d9e1cdc22c8b19070200e2023cb4d00ee153c490402195162c5a00cc213169a1b6c14b8a850e9900465458b1680132d5455a8003097e2aba001c005000608445798cb316a9000e5aa80f3169a0fcc0018b0d0f5200441e385db00f6002400c8003001203cc5aa8b4d07e62a440108ab516a9008653f8a7d0f12131c1ff8697169a1ea458689fb0b022ca44e0869f11760c4446989270d1e1c5460c401996a202fc3a9817d091201f400c89b7157e2aba008c75f151632e464886ff0f1219ec53f812311bd003e5458b5507e62ad4648878914fd00265a680030f522d541f983c701e62ad40048b55156a2d3400187a9161a03cc65989fb008e257415b86d500aa047c622400996a202fc03f8cb313f615ec3af804704a2226415b80f917321a4453f88b505961fdc3ca867680072d54001862915162c5a001c005001e01740a58db5169a180400583c7087e3aec5aa80f31bc6367c169832917e60dc40018f4709e21d7c54580090b9a17142aa8f5d0bb22c642f88a09045e28d417e8a5d14be06ec0088ab516a9004604389e105620a8c66e801116a239ac073816d0b163be40cb849500423e1c6b286711b52) (q (ReplayFast.packedGroup 6 0x378c0a580031aa2138466e82c70ada135c155832917e6162c24a805d0532063414a82b314262d5401684f11e8e122401e83c7087e0a5c437828b1b3e086410d83f50086034c7398e7f0dce3a1c5f78ec3175201dc1b78c41012e0064019814f1df224047a8809d1efe045c7bd8f5d1ecd006614b818d02823d742a9801880672be45b0855b0385009e3a78b4d060a30bc58a868f0e8a3064116818880332da47c380aa801f2d54002818d001e00642db85c10b62030405e8501156a231a00ccb55003218a45448b1680332d540078019017a03045448501162d00660028003052e009c0078b55031a0a5426b828b0566086c2ce803700660f1c2ae8019147a0f9c01884d909be06fa019cf47151211cc0028003001e0a5c145803f1f0e2d5427883f51bc6052c6a884e119ba0b1c2b6838706522fcc75d84d70566063414a859d006e39a43a883eb0a2e125410c821b025e3be40798b4d150a084c3a7843f13f600cc7678f5d016500fe10d8219025100ce5a6801b05ba2c5436d803304ad009e0078b55156a00fc01380c1017a1404463403f8c52231a013cebb1cfe17cc0028de30296000c6a884e119ba0b1c26b82ab07d61b7c24a856d06522fcc0798b55169a0acc157818d052a27ec1dc8ab5001e10fc14b886f0516084c1fa859d1b3e1d3c49080d3006e200c04d8b150dce39a402682a71d9e39cc761881700ee31042c180271d7600146f1814b000635442708cdd058e0fac36f8495087e1b9c1e38297031a21bc62c84bf0ede3e1c7ae847d1df20232013cf4715121d145e98097089a0bf43bf820b0a363e1c044835100f216647bf8f5d16d1003e5aa800f0c522ad4463401998b20f1c2b5855903e21f0402587990ede1dfc15a803f09160bf41dd8664801f016400280030032009c0438b55001e0a5c1c38b4d018a02ec05e80c109c20634079804113c20abc0524041800a000c00c8027010e0a5c1c38b4d00b2003c5aa80f30176063457781470f522c3405e80c109c20f1c10c8271063e168c00382e900821be45448aef13f6008c58b868f12721b840ba8cca810f03041e38297031a176c1e482f1010d009e0798b55000a000c14b8387169a01640c685b313c20abc00780190b2a009c27080c5017602f406080a5951205fc5778b0d13f62ad458b8373031e12b411c4027878e0a5c0c68c59010e0bc4281816b004e1dbc0e680df0f31021e62c83c7010d01660028019018a003c0608de30296000c6a884e119ba0b1c2b68297070e0ca45f983eb1eba2d541e38ebb10de03cc05f8d9f1b522db428b849500b21a4c3ad802b1cd21d442788f471df210fc3738a390de233741638d9f1b522db47348e730a0e36d45a68a8908e605240dd8e6909e23d1c6cf8ef90c0210fc6b28adb135e113c7618ba914c22da47bf81171ef63d9c7a889010d5a333460f405996aa001400c80f3001e0a5c1c38b4d02fe2c6405d80c5031a13844fd8ab5014a084c4f082af00b22b0c347816312721fbc39d825d096102960798b55000a000c00c80bf151211cc14b8387169a2c6455a8b650376003c4fd817f1d76378c0a58d5109c23374163856d06522fcc1f58d9f1b522db428b849509e23d1c0628ef9017602f406086011b6a3d7421f818d10de02940028003052e0e1c5a68b1916aa006405f8ab516ca03cc00789fb15123aec6f1814b1aa2138466e82c70ada0ca45f983eb1b3e36a45b68517092a13c47a380c51df202ec05e80c11eba0f1c21f818d043209c418f8593000e0ba4734875100822b0c1e0868f167a24e446081751d9e194405982fd065502964f08555055e12cc12f8c1902c626bc34786db0d4a24e47678e750e7605d412d80b31f0e193c328860505fa1d9425686e080b32ad44fd817f0d9e060431f89110e6a09743374041854a210c38f84648033001400784e1052e0e1c5a68b55078e0634079829509ae0a2c54282b30426086410d874f000e00642d98041000a0a5c1458213070e006400785b30006063414b8c5916aa2d3458683c701e613b43e0813f062e10741ab89710132049a020caef154202943f080590c122284020830f0a8e26cc4d880fd0fb502965448b1680333aec0028de30296000c6a884e119ba0b1c2b68297070e0ca45f983eb05160fd428b84950436003c10c80071cd21d445aa80f304262d340c68a850e9e135c15982951eba0f1c0528f4709e22a240618b55000a000c007829705160294544847301e60e1c5a6818d150a084c58c8c190f8e13c402e8ebb1bc6052c6a884e119ba0b1c2b6832917e60fac1fa8517092a10fc10d8219000e39a43a886e71ce616440978ef91b3e135c1598295078e2ad425980190d1e3e1c59e80590c12228429288c10a8e13fc17e80fd092e1134522843081871a4c28387e102920f1c349805d025e3be421f8ab507821a3c59e840f11823b3c0598f870c12228429284ff07e20612052c00500ba3aec6f1814b000635442708cdd058e15b414b838706522fcc1f5828b07ea145c24a843f0436003c10c80071cd21d443738e730b2204bc77c8b5501e6084c5a6818d150a1d3c6cf84d705660a541e384350226035458c8f87003102367438bef1d862ea403b808c80331f1c734874f169a18046da8f5d156a12cc6038ac30376333434783530cbe2cf422788c10149003e0028003052e) (ReplayFast.packedGroup 6 0x1c0c680f30b622a1410989d3004203cc4fd8005052e0e1c5a6818d0b62084c5428b55156a1d3c0068b19086900865aa80118e9e036a007c00701e6274c4fd800f12ca0f644e5400f8042001c4e980f3001e004406280bb16f9003e0078021800e274c0798399000a007c0038003052e063401e802b017a006c57f889f151228bc6098561037e0d7c6128c0d0a060c7c010402b800a007c001803d000e0a5c0c685b1064a055c61282fd06be2bfc54481bf0ac228ba010c1cd0cc5006e5c284d08033139c5fd40118a0e03cc0028003031a27ec01e8297070e2d34003829509ae16c454282b304262d5455a83b90e9e311445c8807172e2fec3cc856103e219e44d68834801f03cc4fd800713a60f1c0028297070e2d340c685cd0d26084c58c8b55156a0ee449082af150a211c05d8b7c800f2d541e3800500060a5c0c6800f16a20a6401e800715de00441e38297031a18a42cd8141153e2c5a008c0110b82167c4f0828d02820acc2ad80fd07ce0df400c4011800a000c14b8387169a003c5a88b55000e2bbc244818d09c203cc00880bb003603dc65e864f04d203c40f98c91055e2f4c4fd869107a60efc64a401b800a000c0078b51000e00b45778b550022031477c83c7031a02ec21f8ebb1cd60f6c6f1814b1aa2138466e82c70ada0a5c1c3832917e6162c24a8b4d00c23b3c3728ac912e225cc58686011b6a13c47a3803d053221bc0798f871aca2b6c5e28b6d0ea239cc40b836f14c2025c00d85950baa168c6cf89e1051a26bc15782b30d4a284c01985a70d5e10dc7618ed712023d4404e8f7f08be3dec35883790d561aa44fd8a6d1cfe268c616401b878e0a5c0c68141153e2c5a00cc2fd02a900461e38297031a16c42d180550281001e003800f16a2000c1e3818d16aa0a5c00886290b2e050454f8b168023001c0078011018202f42808018802303cc5aa8005078e000c0c6800f16a20a5c1c38b4d02fe00b4244803d0532138414a84d70b622a1415982130432086c2ce85ad0e9e050454f855b007203f41f38afb03c20bf41ad8325191211344ed830100a6229455a8621060a004200cc0051eba031477c8003031a2d4405d8ebb1cd60f6c6f1814b1aa2138466e82c70ada0a5c1c3832917e6162c24a8b4d16aa00b42788f47091200f414c843f10de03cc7c380190b3a17544f0828d1b3e0abc1598da9142600cc5b684370ea239cc37380b3011a3b3c73f88c1005e2ef455a839b092e05a439c84bc80332d441e38003031a0a5c0a08a9f162e2d52008c09900e5001e002805d16aa000c0078b51005a13c47a383c7031a10fc75d80f3003202f400886291756187c00d85f50b92367c01580070e4205640108abf14f900ae5a88e6b07b6378c6a884e119ba0b1c0a5856d190e2fcc2c584951b523e1c0628ef9007a0a640c6886f1cfe2c5c5e48b3b153e2fb414e8af91426256c3738a3900562d442448c2f17360edc4f4858d04d230ac281402b9d9e205c530809701120aec03c85991efe024c7a889011dae3b0c5f78e871ce612dc6b28ada803700140078019002218a430f80c51df2000c0c68b5101762d54016805d091213840798b4d02fe00ac2838d9f007e27ec58b87d1153e081c54382e317da0bf457c8b930552006a01fc00500062d440168f471d7639ac1ed8de3029635442708cdd058e15b41948bf30b16125421f8da916da1d443738a391f0e2d54278803d053206344378e7f162e00fc54f829d142500ae0078019002218a45aa800316a20f1c0c6829702822a7c58b4021891200f414c83c7052e063454f82e3013e2fb414e83f107fa2be41cd80211645006e52c806480232d54002800316a201742788e6b07b6122401e8299078e063475d814b1aa2138466e82c70ada0a5c0798de3070e2d341948d9f17e636a42c58b6d092a1d44008801b1f0e03dc2a9808b197a262c01d864f04d203c414e81f300de0abc159803317a62c64603800b04ae0a943b883af0a7d006e002800316a22d5401684f11d7639ac1ed8de3029635442708cdd058e15b414b838706522fcc2c584951b3e36a45b68751002210fc5a680c51df2063405d805d1e8e122401e8299003600ac60682af05660a8c1cd80331eba10dc24b80b3097a3b3c0a18bbc8037031477c800500060a5c7358de3070e35442708cdd058e367c6d48b6d16a200b47a38ebb07b6052c2b6832917e6162c24a843f0ea22d542788041000a000c0c682971cfe2d440168f471d7639ac1ed8de3029635442708cdd058e15b41c3832917e6162c24a843f1b3e36a45b687510dce28e47398db516aa13c4079801b1aca2b6c23d8ec31752298404b808906a201e42cc8f7f1eba2da2020cecf1eba02ca008c0c51df203040168f4709120f1c21f8297031a17343498141063e3d742a981e11f0e004200ccb55000a000c0078b51005a01742788f471cd60f6c244803d0532063421f8ebb029635442708cdd058e15b414b886f1bc60a5426b82ab05660ca45098bf30b16125400c86290c563e1c77c80410066367c21b8da916da1d443738a39007e39fc58b839b092e2a7c17184bd128e0bd409b80488083003c00c862900062d440c68b55078e0a5c0a08a9f162d00fe1638da916da39cc7438bef1d862ea403b8a61006f240404b8f510112027405740199d762d4473583db000a)))) (q (q (ReplayFast.packedGroup 6 0x3cc00289fb1bc6052c6a884e119ba0b1c2b6832917e60fac0488e7f00163be40078f47169a0004003886f09e212ac55a8bd311ce00847358b3b18ae002406080bd017614040068f871eba23c412b8d6515b62f145b6801501410026001801b03d607cc0078b4d17a6239c0028de3029635442708cdd058e15b41948bf307d6024473f80f3000e063400580211cd62cec62b8829095613c40f78add1df22bfc7a386011b6a00f414b886f150a16c46cf821307ea35940138e7315b602e423d89af1472041c3528a610d52025c762800912023d4404e8f7f022e3dec7ae8f66802b255c00a40218e6627ec57f89d318661d644e1401b8006063401e8297197a070c2b28b1716a9002e003800f15fe2d340028003031a00f4000829701e618ac06283d9108e049423f8a850426086410d883501ea23943b1801b03a6002c0538b5507a21d3c55a888903f22d041b4401b969a2bfc0e181c902aa15942b082fd113e19e41b488090b5e2d045aa400f800606340008bfb09c5002e281862b00e2312a000c0010c5618a400380f30016006c0028001000e18ac14b818d01e6003c15583ef017627ec06b401b96a2274c544889f08021a5c2ee801982a61d0a007c00116aa00f40038b4d001e275c60289cf13aa03cc315862902fe001c14b87330fa22c5c5368bc91442206454f883502be08ea007c005000218ac77c800b1e8e378c0a580031aa2138466e82c70ada0ca45f9800f1cd6001c079869712ae21bc5aa8629169a257c6b28adb178a2db41ed858b1ce6164413d80b914723b3c25586011b6a00f42788aff1f0e0a5c0c68b7d162e22646668a9f0eb2251c5f683a903fa07cc6cf8bd3135e06ec2278321020e0062008cb4d162a004200ccec514c23b5c01b4011969a27dc36d83b1024e035a007cb55000218a455a88c680170004315800701e6002c5a889d3001e02ec5be400f800e03cc000862b00162d444e9869712c22eac25780050016135c0008b5116aa17ac58c80f30c5618a41558b4d02fe0abc00389d30d2e257c309861f00060a5c0c689fb16fa270c09387a50ed61c2c3e384b3162e06c43448a8d10320aa43348ab712ea2ccc3cc400b80160014001818d052e31645aa80010c56184c30f800701e600f45c280670abe2fb400f829d03e2006c1d280bd0bbe135c43a837f08820aac18682f717ae142c5a689fb003211844d684ab01ae17245b786ff082e2cfa005cb55000a00043158629000e03cc55a89fb01ae1bfc05d84d7162e29b415782ab169a12ac0bf8011000a000c000862b000e03cc4fd80d70176135c155861f031a0a5c309862916aa2c5c54f8b4d09560abc14a8bab17da07c400584af007a17ac09e89ad0cb600a4080800e80232d440d889d3167e2a344f883990f4a1dac0db874d0d121d3c3888b19160e200c2f68cd90b9219842838220801f0bdc5b7400b969a05fc4fd80d70dfe2c5c55a81b1167e2a3446e89f10f4a0f4c388874c8003001414b8387169a001c00084ab16a900065aa80f3000a000c0008b51052e0e1c5a6800b01ce001c57f89fb001e063439989fb003e039c01e82970432086c18f83a507f20c3c61282e705fa055438f80110176035a008c1f103da00f414b806313ae1214248813d01f6255c6108588801f0a2c05d80d68017001c07989fb0016031405d80d6801b1a3c62883d28017001c0068aff0002001414b8387169a063427080f30b622a141098b55156a1d3c0078ab516a205fc2d8821b0432084c14b8a8513f62c64561868f00160f4c3b58759128224f414489f1150e2c5c5178553076a2e42007c00f1df20f643498003000a06342d8821301e60a5c1c38b4d150a1d3c10d821909ae0acc14a8b5113f6001c270847f01ea23940a7858f0aca158c2ad81f916c21bd43e28105081e04ca007c0f3000a000c14b800d031a00045a8803d000e2bfc1c38b4d150a16c41098b55004e1d3c2788de3029635442708cdd058e0fac2b6832917e639ac2c58e7f16760fd40758f47001e15942a981f91f0e03747ae80a0801f03cc0028003052e00340c6800116a200f40038aff070e2d3454285b104262d54013874f09e2378c0a58d5109c2337416383eb0ada0ca45f98e6b0b1639fc59d83f501d6086c10c84d71e8e2fb40f981d517a6195c42f8f871eba0282006c0f3000e27ec00680c50176035a006c3c7000a000c14b800116a200f40c6879903e2157c14e84d705662e5c4d68bfb046613d4349829f0b1a04f4080865a801333341ba4001800a0a5c1c38b4d000e00042558b548003000400380f313a60e62000c00f00060a5c003818d01e600340108aff113e2a2400880c513a602ec5ee816716aa036c51782a5181e158438f81bf061a00240068021000e0014007801113a62d5406d8aff052e227c5448bdd1072298c0608387169a13840798b1900562bfc5c78b4d016a2a24109831f1086000451f877302a60742015c02b0b9900263498009021e110408484328057274c3f28a89010602ec4fd89090af224e439c83fa8023001c0028297070e2d340c680f30b622a1410989d300222d52010c007004203cc06280bb13a62df2010c5db001e00140c68007052e16c410980f3070e2d345428b550e9e274c3498b190f8e0f04162400d800e03cc00680c513a602ec5be400d801e001414b8387169a) (q (ReplayFast.packedGroup 6 0x2a242f980091df2155c6b2844916aa2ad424c84f1029a11cc0078db70c0e192c6a886df17e6139424a843b0dca034c51c881714c200ac05b80bb168e33745be81bb199a0b8473a81a1038a3b5c4808f51013a3dfc0108f5d1ecd00ae0008b57000e006c4b9897116aa2ad40078a89162e0f2c002802900ea2bbc1558297031a233c24f828f073e0f3429a85210a5a14f410686ed0a7e098c3dc8245033201142b080530bda1bf200dc00116ae0a5c0c6801b0bed009e0008b5715de0a5c0c6896d00360f52004c029000a066c004400b998e058458b400995122c5c5aa4007801600045ab800712c22bc4004802905560a5c0c683f70ce619143ba88cf08522c6405b80bd17ce031c06b8b4716a2122c01e80670056017c0368171004d00ae5a8855f06fe2dbc3bb82f707f21c7c0ae81ca804f0c3c2814007801600242f2800500520aac14b818d00022d5c5aa8ab508561604003808f00fa10f41ab80bb051e083401383cb12e21074439800f0bf217bc1148483091a2adc05880e90f31001e0058009005200045aa8007085627ec5ab85e50b0213b455a8297031a00ac05d8bc90faa0cfc4b8800f18b21f0443083ed0d3a0c3417c84a916e217842f1806b094a036425d402b80022d5c00580090bca00a45aa8007085616042768ab5000a0aac14b818d119e127c147802b079625c40078c590f8221841f6830d194a12a4016899700d617842f184a507220e4c11b81e8805700140148297031a0aac147800116ae233c5aa8007001207ec3a0802b0062013c5298389070a0e2c01a8b26805700a4106800116ae002c00485e516aa10ac2c084ed156a0a5c0c68085124601ec007872a80130a5c0c6800116ae00244b0801b07ed00260008b57052e0634004807d087a00bc004800116ae00ac05b80bb06ae2d1a015cb55001210f4014808f000a2ad41558297031a127c147802b041a00cc0188799118e016c29e8a1d008a2d1c02988a5004e246c64683cb19b632b2019c00500520a5c0c682ab051e083424f800116ae233c5aa8007001210f40478ab510960214178887308a6265424685e1015a10bc039811100a62adc1f4852d118d00be5a8848905f62bbc4398b710326006e5e488ce801300a4000800b16aa01d45ab84ed005e2d4401e806709120bec2c6851d001202dc5e48b4712e227ec1e9869115a22a5413482271966006a004c00116ae00bc5a8800516aa1c740148075052e063446780091966006a017c00116aa2d5c2768ab5052e063401780b701762f245a3833f079625cc4b8800f18b21f041f6869d084e03640df84f2805f00045ab800500522d5403a84ed156a0aac14b818d119e127c147820d005631643e0886107da0be40178199118e14f40228053114a2c0448d85f71262103c65284e7065d00be55a8245010a231c29e853505d500b62d580ad194900ae0c6829700022d5c4678b55156a25743c0878903fe2bba005c02b005a11f4005402b80022d5c5ae83f7005500b60008b5716ba0fda015c00116ae2d542768ab5000a00a41558297031a23dc1078aa50c4a18640cd8b5d08fa2c5c5578c590f8214fc476844705f201fc28385e102722b1453487bb151a00ac425830b005a056c26e8493155500b618587b908c6056a015c297031a00045ab803103321e642b08ab70c8e19e4154821f08ad004e0f68012805300045ab8b4d16aa2bbc24c402780fa22b443988b70109008604b860a80073b3c21f80028037157c14b818d00022d5c57782330326050200cc07d087a102a00ac53511b500465488b57148e32e45778b570c820f34112897314760adc53f400f856e2572004c3b50a7a0022006c9fb0d221f5a005c3c310e500261068284800f2d5c4b6846e80071b9403440018002001c0028297031a03cc0048b5100060aac1088af30f660fbc06080bd13a61a5c51e8a89113e177400c8400800700245a88001000e000c14b80f313a6002c1648aff1512227c3f185dd0ac21d640288bdd037e146c0068a7502a62cfa006cb4d000a0a5c0c680f3018a049454282130e9e2d52005c00700122d444e9800300020a5c544889f17ba138c26d81be8013001c0028297031a03cc00482ab0f660fbc05d89fb01ad00260028003031a0004003814b1aa2138466e82c70ada0a5c43780f31bc62d346da83eb06522fcc007800b001218a430f86130b6e2d54008800d03d607cc1018bd310523b3c2788f871df22bfc7a38ab5162e231c1038e6b1aca1584666858b07521ca462986a11ce609b42c8827b020e1b94530836f012e022415d80790b323dfc7ae8b68801b00f40e18565162d002600483a1000a007c005800f031a00045aa800d002a13242658046802b00146f180031aa2138466e82c701e62d3400389fb1df23d1c0a5856d06522fcc1f58db51f0e005405d80d6802b03cc00181eb03e62f4c41481ef15ba001c25584f10c0200142708cdd031a21bc6a88de309ae16c46cf83f51aca145c7ae8adb135e33343528e750b2209ec16f8bef015202cc7678c2101fe0202006c003007a063414b81c30aca32f458b8b548013002c0038b4d0006063401e8001052e03cc4fd80090c52187c30985a50b6a035c3e880bb16aa05fc55a8733002229b458b815f153e2a1c5f689f102f2026404a840f195a03ec220400996aa000c00d81f303d6) (ReplayFast.packedGroup 4 0xe241c982cf0c3618241848115002900365aa800300520aac0c68ab519662c5c29588c7153e2d4429f848905ea0b8a004c00116ae2bbc01482ab052e06341ea8b5d119e10a405b86c6800700045ab800715de00a40028297031a0024152801b079625cc4b88075011e10f45aa8ab5001e000c006802316a200f4244898b0032158463a89410a0a0ed429e820d11a900360008b57003625c41e5802715de00a414b818d1626190c4678ad1016e00345a34003800e00045ab80090016006c4b9897116aa2ad40078d51120e13c457784990796009c77c82a51cfe3aec7a38005031a378c7c388c7162e0b545a88e6b040e181c32584890ac22fcc00c8c7501222cec06e849512b63d74001400b80fa00045ab8aef000a00a41558297031a2d7447b847d07aa17dc32683cb1632023c21e8019085a028c45b884a801300045ab8029000a0a5c0c6801b12e625c40048b51007a12245aa8ab50016154c007803b0ee21e4c1a0853d067626ea005c00716aa13c40008b5715de12640048b51091207dc01e8e6b004e39fc75d8f470052001414b818d1bc63e1c6598b170016354416a8a9f004a241c32589471df22fcc2dc80911676256c24a8f5d0005003e5458c78801300045ab801b12e225cc013843f1d9e39fc75d800715de3d1c002886f1bc6))) (q (q (ReplayFast.packedGroup 3 0x3b0c31d8ccd05c1005e5a8803d145500560008b5715de00a41558003001200345aa8499011e0a5c0c685f70c8a084c4678b19048603041b08182802300440008b57000e2bbc01480050556000c0068b550932002c03e801d002e10f403a8297003e122465a81ad109605c446a805f00ae2c642fc86450796033c08585e70c5e0c6c31a401196a22d545448b16801b003401482ab000606342958943002a0952007ca8916ae2bbc155818d141200443af8cb911261edc3da842915a2295c52c800f056e046c33f8ab3190a0f5c18140158012000c186800500520aac0c6852b12860fb42b7807500022d5c00d83cb0952) (ReplayFast.packedGroup 2 0x2bbc0148003001200345aa8499052e06340478015083a190c46780b719ba0f1443784490c962fcc30380110ade36dc2788f5d00163be403e8a25087a10fc2158ecf1d763d1c0078d5115b610ec28b84950dca28e400c848913162dc42b080c8803339a43a88e73102e29845b48f7f00423d9c7a889011dae)) (q (ReplayFast.packedGroup 1 0x2d5c4b0801a800700045ab8aef000a00a415582970006003404780130022005420e8b190bf217bc65788d50c2e14f400b8d65000a378c0008b57000e) (ReplayFast.packedGroup 0 0x16962d145a480030002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008240800840000004000100000000000004000a000000810200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008240800840000004000100000000000004000a000000810200000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008240800840000004000100000000000004000a000000810200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 52, 59, 85, 87, 102, 156, 174, 202, 207, 219, 226, 229, 235, 250] 0x40008240800840000004000100000000000004000a000000810200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
  · change Q7.OrbitH7.ext p d 51 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j6.mp hpred)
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
    exact (j7.mp hpred)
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 101 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
    exact (j8.mp hpred)
