import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xde1a433863) (leaf 0x121812))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x13a26c4681d) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1c23646a8c9)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x130830))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x17e2c45782f) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1be33c6584f)) (.fork (leaf 0xe21bc35867) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ca2b452825) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1d639c71863)) (.fork (leaf 0x16224447889) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x1ba36c6a8d3)) (leaf 0x16e29c4b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340880d) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1d21a433849) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x19226444809) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1e22c457891) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1e61dc39853) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x5b036)) (.fork (leaf 0x1d62ec568ab) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1e23a4738e5)) (.fork (leaf 0x13225c4a889) (leaf 0x125643274))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0xbd5732e4)) (leaf 0x3e85f0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 38, 70] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(prev h 3 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1a632c61883)) (.fork (leaf 0x1ce1bc33827) (leaf 0x123896))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1de39c678af)) (.fork (leaf 0x1ba2744681d) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1021fc3d85f) (leaf 0x106e06262))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xba15426845)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1b635c69853)) (.fork (leaf 0x108a0f) (leaf 0x12a824))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1622a453889) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xb4561234)) (leaf 0x1f22e45b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1b6334658c3)) (.fork (leaf 0x1d61ac3184b) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1822844e891) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x2023846e8a1)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x11161b434))) (.fork (.fork (leaf 0xe214427811) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1e62d4598a3) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1ea1d439835) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1322240c809)) (.fork (leaf 0x1da2f4568a5) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1762744d88b) (leaf 0x12be50278))) (.fork (.fork (leaf 0x10aa13) (leaf 0xc4d82302)) (leaf 0x1fa2f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 1 2 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 5 7 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1ce1bc33863) (leaf 0x122894))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x17a2844e81d) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1be3746d8cb)) (.fork (leaf 0x2f43e83f07c0f61a82d03a) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xda14426845) (leaf 0x620bc1682b)) (.fork (leaf 0x17e2bc5388f) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xde1ac2782f) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1da3a4728a5)) (.fork (leaf 0x16625449883) (leaf 0x13783e))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x1ee3cc738e3)) (leaf 0x3d85f0b816e2c853096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x19231c62889)) (.fork (leaf 0x1d61b43584b) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x14227c4e891) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1be36c6789f)) (.fork (leaf 0x13a2444688b) (leaf 0x134838))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1161b1) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1b235c63897)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x640a813024043084)) (.fork (leaf 0x1d62bc5588b) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1f23a472869)) (.fork (leaf 0x1b22844c889) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xc157b2f4)) (leaf 0x1822f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(low h 61 [62, 63, 53, 45, 29, 125] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(bitC h 23 1 4 (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 4 7 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1aa334648c5)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x124898))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ea3cc71873)) (.fork (leaf 0x14227c4d897) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x18622c41803) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xee1cc33863)) (.fork (leaf 0x1622bc56891) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ba3646a895)) (.fork (leaf 0xf61d439853) (leaf 0x12b826))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x2023c460881)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1ee39c53867)) (.fork (leaf 0x1ae27c4c897) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xb8569236)) (leaf 0x17a2ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1b633c6588b)) (.fork (leaf 0xfa1b43582d) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1f23dc738d7)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1d6394718c3)) (.fork (leaf 0x19e2bc4788b) (leaf 0x114621440))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1ba354668c5)) (.fork (leaf 0x1e62ec59893) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1b235c6a899)) (.fork (leaf 0xee1cc33837) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xd212423809) (leaf 0x7a0d40e815)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1b627c4d88b) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xc8589310)) (leaf 0x17a2b44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 2 3 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 6 7 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1ce1bc34867) (leaf 0xce595242))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1da394668ad)) (.fork (leaf 0x17a2844e88d) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1f23646a859)) (.fork (leaf 0xfe1ec3986b) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x7a0d416825)) (.fork (leaf 0x15e2ac5388f) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xfe1bc35867) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1ee39c6b877)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1e63ac71863)) (.fork (leaf 0x16228448889) (leaf 0x11862926c))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x1d239c728e3)) (leaf 0x3d85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1ce35c63847)) (.fork (leaf 0x1d61b435863) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x19623445883) (leaf 0x10de14266))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1be35c4f897)) (.fork (leaf 0x1e22c4568a9) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1e61cc31853) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x79072)) (.fork (leaf 0x1d62bc558a3) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1d239c72869)) (.fork (leaf 0x1422644a889) (leaf 0x126645274))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xbf57723a)) (leaf 0x3e85f0bc1762c85503a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 4 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1aa334628c3)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x2023c4768e9)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x20220438861) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xde1ac2784b)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1e636c698c3)) (.fork (leaf 0x1021c436851) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x10ca17) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1d22a452889) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1aa2744a815) (leaf 0x11f637270))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xb6565234)) (leaf 0x1f22e45a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1d63346588b)) (.fork (leaf 0x1d61ec3582b) (leaf 0x12789e))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x3e83f07c0f51e43505a074)) (.fork (leaf 0x1c22844e821) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1ce394718c3)) (.fork (leaf 0x15e27c4888f) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xf21dc39837) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x10c147) (leaf 0x13a2340e80d)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1d632c5586b)) (.fork (leaf 0x1b62744d81b) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xc6d8623e)) (leaf 0x17a2d45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 1 6 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(low h 122 [121, 124, 126, 106, 90, 58] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 6 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x2023045e8b9)) (.fork (leaf 0x1ce19c31847) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1fe3bc758af)) (.fork (leaf 0x17a2744a81d) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1021f43d85d) (leaf 0x105603262))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x1722d41c835)) (.fork (leaf 0x1de2fc5788f) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1e635469893)) (.fork (leaf 0x1de1bc3384f) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x110a1f)) (.fork (leaf 0x1ce2bc53827) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1da394628a5)) (.fork (leaf 0x16a2644a893) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xb255d2b8)) (leaf 0x1822e45b8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1d232462889)) (.fork (leaf 0xf61bc3582b) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1822844f891) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1be35c4f85f)) (.fork (leaf 0x15a2744888d) (leaf 0x110619430))) (.fork (.fork (leaf 0xc214427849) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0xf21d439835) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x12620c09803)) (.fork (leaf 0x1d62ec5582b) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1da3ac658ab)) (.fork (leaf 0x17627c4e89b) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x10215d) (leaf 0xc357f23c)) (leaf 0x17a2ec5a83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(prev h 0 5 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(bitC h 45 0 0 (by decide)),(inc h 5 4 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ae324638c3)) (.fork (leaf 0x1d21c434867) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1ee3cc59873)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ba3546685d)) (.fork (leaf 0x13224444809) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x2023f44087d)) (.fork (leaf 0x1e22c4578a9) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ba35462895)) (.fork (leaf 0xf61dc39853) (leaf 0xf15db256))) (.fork (.fork (leaf 0x9611421803) (leaf 0x7)) (.fork (leaf 0x1d62bc568ab) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xba56d236)) (leaf 0x17e2ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1d636c6584b)) (.fork (leaf 0xfa1b42682d) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e6394718a3)) (.fork (leaf 0x10d18f) (leaf 0x115623444))) (.fork (.fork (leaf 0x101153) (leaf 0x1ba36c668cb)) (leaf 0x1ee2e45b8b3)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x1b235c64859)) (.fork (leaf 0x1021e43b869) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xb214424809) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1622bc5388f) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xca58d240)) (leaf 0x1822fc5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 2 7 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 91 [92, 89, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 7 4 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xd219c31827) (leaf 0xcd593242))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1e23b4728ad)) (.fork (leaf 0x17a2744d81d) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1c23646a859)) (.fork (leaf 0xfa1ec3983b) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1422741081d)) (.fork (leaf 0x1622bc4782f) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xe21bc3384f) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x16e2a4538a3) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1e63ac718c3)) (.fork (leaf 0x16224446889) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x1be36c6b8d3)) (leaf 0x3d85f0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1ae31c61847)) (.fork (leaf 0xf61bc3686b) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1c237c6b89f)) (.fork (leaf 0x11e23445883) (leaf 0x10d613266))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1ba3544e895)) (.fork (leaf 0x1e22c457831) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1e61ec39863) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x72064)) (.fork (leaf 0x1d62b45588b) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1d239c728c9)) (.fork (leaf 0x1722644b889) (leaf 0x125e44274))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x11d80a)) (leaf 0x3e85f0bc1762a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1ce1dc33847) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x2023c4778e9)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1021fc2f83f) (leaf 0x10760740c))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xa213c2684b)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1e635c69893)) (.fork (leaf 0x1021c437851) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x2023fc778bf)) (.fork (leaf 0x1d22a453889) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11e635270))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xb5563234)) (leaf 0x1f22e45b839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1d636c668cb)) (.fork (leaf 0xf61ac2582b) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x14227448821) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1d639c728e3)) (.fork (leaf 0x13e2444788b) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xc214426849) (leaf 0x17e2ec578ab)) (.fork (leaf 0x1762dc598a3) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xfa1d42a835) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x19222424809)) (.fork (leaf 0x1da2b44682d) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1d638c6586b)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1021842e859) (leaf 0x11f88e)) (leaf 0x1822f45a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 1 4 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x2023045f8bd)) (.fork (leaf 0x1ce1dc33863) (leaf 0xd159b244))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1de3ac738af)) (.fork (leaf 0x1ba2744a88d) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1be36c6589b)) (.fork (leaf 0x10817b) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x1622b41882d)) (.fork (leaf 0x17e2bc5382f) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1b635469853)) (.fork (leaf 0xfe1bc3384f) (leaf 0x1298a2))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1d2394628a5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xb215422815) (leaf 0xb155b2b4)) (leaf 0x1722dc5a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1d232463889)) (.fork (leaf 0x1d61bc35863) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1c22844f89d) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1be35c6789f)) (.fork (leaf 0x15a2744688b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1da394568a5)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1be35c698c7)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1d62ec558a3) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1d239454869)) (.fork (leaf 0x13e2744d893) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x11e88c)) (leaf 0x17a2ec5a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 96 [95, 94, 128] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(prev h 0 3 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ca354668c5)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ea3cc59873)) (.fork (leaf 0x14227c4781f) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1fa3746d89d)) (.fork (leaf 0x18624c41803) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x2023c440871)) (.fork (leaf 0x1622bc56831) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1b235462895)) (.fork (leaf 0x1e61d439863) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x5)) (.fork (leaf 0x1762bc568ab) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x16e27c4b893) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xb956b236)) (leaf 0x17e2ec598ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1d636c658c3)) (.fork (leaf 0x1da1b43584d) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x16a2b4528a3) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1d639471863)) (.fork (leaf 0x15e27c4780f) (leaf 0x114e22442))) (.fork (.fork (leaf 0x2a43483905a0ac14c21012) (leaf 0x1be35c678c7)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1c23646b899)) (.fork (leaf 0xfe1dc33837) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xb212422809) (leaf 0x13a2540e815)) (.fork (leaf 0x17e2c4578ab) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1b627c4d81b) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x120890)) (leaf 0x1822fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 2 5 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 41 [43, 45, 33, 57, 9, 105] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 87 [88, 85, 95] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xd219c23827) (leaf 0xcf597242))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1422744681d) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x3b03e0700d91a83204c058)) (.fork (leaf 0xfe1ec3583b) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x7e0dc17827)) (.fork (leaf 0x15e2ac4782f) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ae35469853)) (.fork (leaf 0xde1ac3382f) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x10813d) (leaf 0x2023e47b8f5)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x340580a012223846010) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x1ea3cc728e3)) (leaf 0x3d85f0b816e2c853036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1101c7)) (.fork (leaf 0xf61b43582b) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1f23d4798e5)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1be36c6b85f)) (.fork (leaf 0x1962ac45883) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x14227c4e89b)) (.fork (leaf 0x1622b448831) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x10b11b) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12d82a))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x610a212422843084)) (.fork (leaf 0x1d62ec578ab) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1b22644a889) (leaf 0x126e4648a))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xc05792f0)) (leaf 0x3e85f0bc1762c85509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(low h 108 [106, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 5 (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 4 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1ca354628c3)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x12622c41803) (leaf 0x10960b414))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xea1cc2a853)) (.fork (leaf 0x1622bc568a9) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xee1d439863) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x2023e460881)) (.fork (leaf 0x1d22c454889) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1ee3a473867)) (.fork (leaf 0x1ae2644b893) (leaf 0x139842))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x11b806)) (leaf 0x17e2f45d89b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1d633c658c3)) (.fork (leaf 0xe21b43584d) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1f23dc798e7)) (.fork (leaf 0x15629451883) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ce39471863)) (.fork (leaf 0x15e27c4788b) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xe214426811) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1e62dc59893) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xfe1dc39867) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xa212423809) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1b627c4d893) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xc758730c)) (leaf 0x1fa2f45a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 6 5 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x19631461883)) (.fork (leaf 0xee1bc33827) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1021fc3d877) (leaf 0x105e04406))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1de2fc5782f) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0xeadce252))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1171a7) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x16a2744a893) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xb355f2bc)) (leaf 0x1f22e45b8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1d61bc3584b) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1c22844e899) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x2023846f8dd)) (.fork (leaf 0x15a2744680d) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1762d459893) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1ee37c6b897)) (.fork (leaf 0xfa1d439835) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0x18620c21803)) (.fork (leaf 0x17a2c45682d) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1de3ac718cb)) (.fork (leaf 0x1762744d893) (leaf 0x13c848))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xc3d802fe)) (leaf 0x1fa2f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(bitC h 18 1 5 (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(prev h 0 7 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(prev h 5 5 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ce35c648c7)) (.fork (leaf 0xf21a433829) (leaf 0x12581a))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1e638c59873)) (.fork (leaf 0x1be27c4781f) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ba3544e85d)) (.fork (leaf 0x19224444809) (leaf 0x1338b6))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1822c457891) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ea3746a855)) (.fork (leaf 0xee1cc31853) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xc611421803) (leaf 0x4f01e)) (.fork (leaf 0x1d62b4558a3) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1ae27c4b817) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xbc5712e0)) (leaf 0x1762cc5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1da3746684d)) (.fork (leaf 0x2d83b03e0700da1a83202c) (leaf 0x128820))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1d639c718c3)) (.fork (leaf 0x12223c46889) (leaf 0x1368bc))) (.fork (.fork (leaf 0xb215429845) (leaf 0x1be36c678cb)) (leaf 0x16e2cc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1f23646b859)) (.fork (leaf 0x1021e434839) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xd216424809) (leaf 0x4207c0e81b)) (.fork (leaf 0x1622bc5382f) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1ba2744d895) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xcb58f240)) (leaf 0x17e2ec5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(prev h 3 4 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(low h 54 [53, 56, 50, 62, 22, 118] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 7 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x17e2ec5789f)) (.fork (leaf 0xd219c31847) (leaf 0x121892))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1c23646a899)) (.fork (leaf 0xfa1ec3986b) (leaf 0x1308b0))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1de2c45788f) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1be33c6384f)) (.fork (leaf 0xe21bc3584f) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x15e2a4538a3) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1e639c718a3)) (.fork (leaf 0x14224446889) (leaf 0x11762744c))) (.fork (.fork (leaf 0xba15429815) (leaf 0x1ea3cc6a8d3)) (leaf 0x1ee2dc53837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1d21a433829) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1922a444809) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1de33c5788f)) (.fork (leaf 0x1622bc48831) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xf61cc31853) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x6a054)) (.fork (leaf 0x1762b45582b) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1422644b889) (leaf 0x125643484))) (.fork (.fork (leaf 0x109159) (leaf 0xbdd742e6)) (leaf 0x3e85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(bitC h 43 0 4 (by decide)),(prev h 3 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1c632c61883)) (.fork (leaf 0xee19c23827) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1de39c5786f)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1021fc3b86f) (leaf 0x107607262))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xde19c27847)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1e635c698c3)) (.fork (leaf 0x1021c43786d) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1722a453889) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1aa2744c895) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xb4d62234)) (leaf 0x1722dc4c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1d6334658c3)) (.fork (leaf 0x1d61ac3182b) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1c22844e891) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x2023846c8a1)) (.fork (leaf 0x10e18d) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1e62d459893) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xf21d42a835) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x15222414809)) (.fork (leaf 0x15a2944682d) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1d638c658ab)) (.fork (leaf 0x1b62744d88b) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x11f80e)) (leaf 0x17a2ec4e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 1 3 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 94 [93, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x118a2f)) (.fork (leaf 0xee19c31847) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1ba2844e81d) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ba36c6589b)) (.fork (leaf 0x102a03) (leaf 0x103e00260))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1de2fc578a7) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1b635469893)) (.fork (leaf 0x1de1bc3584f) (leaf 0x129822))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x16625c49883) (leaf 0x1378be))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xb0d5a2b2)) (leaf 0x1722dc5a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1b232463889)) (.fork (leaf 0x1d61b43582b) (leaf 0x12681c))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1822844f89d) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x15a2444688b) (leaf 0x1348b8))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1ee3646b897)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1d62bc5582b) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1d239464869)) (.fork (leaf 0x1b22e44c889) (leaf 0x128649276))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x11e80c)) (leaf 0x17a2ec5a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(prev h 0 2 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1ca354648c5)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ea3cc69873)) (.fork (leaf 0x17e2844f897) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ba36c6689d)) (.fork (leaf 0x14624c41803) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xf61cc35863)) (.fork (leaf 0x1e22c4578ad) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ba3646a855)) (.fork (leaf 0x1e61ec3a873) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x20238460881)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xb8d6a236)) (leaf 0x17a2ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1d633c6588b)) (.fork (leaf 0xda1ac2682d) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1d6394718a3)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1ea2f45a835) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1b235c6a859)) (.fork (leaf 0x1ee1dc39837) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xa212422809) (leaf 0xba1540e815)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13065927a))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x120810)) (leaf 0x1822fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 2 4 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 90 [94, 122, 26] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x17e2dc5789f)) (.fork (leaf 0xee1a433827) (leaf 0xced96242))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1da3945686d)) (.fork (leaf 0x1ba2844e88d) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1b23544c859)) (.fork (leaf 0xfe1ec3983b) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x15a29416825)) (.fork (leaf 0x1de2bc5588f) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ae35469893)) (.fork (leaf 0xde1ac3384f) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x2782f03e04007a0e81601c) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1d2394718a5)) (.fork (leaf 0x1a228448889) (leaf 0x118629450))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1da3ac728e3)) (leaf 0x3d85f0b816e2c84b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x38c398670c818e30843046)) (.fork (leaf 0xf61b43584b) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1be36c6b89f)) (.fork (leaf 0x19623c45883) (leaf 0x10de14426))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1622b454831) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03806c0900a) (leaf 0x1be3646b8c7)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x2102202402803004)) (.fork (leaf 0x1762bc5588b) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1722644a889) (leaf 0x126e46274))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xbfd782ee)) (leaf 0x2f85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 22, 14, 62, 94] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 29 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 9, 5, 29, 45, 77] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 4 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1ca334628c3)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x2023c4748b1)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x20220430841) (leaf 0x10960b264))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1a233c2884f)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1e636c69893)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x2023fc60881)) (.fork (leaf 0x1722c454889) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1de3a4738a7)) (.fork (leaf 0x16e2644b893) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xb6d66234)) (leaf 0x17e2f45d8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1b633c658c3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x10f1f5)) (.fork (leaf 0x14e29451883) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1ce394718a3)) (.fork (leaf 0x19e27c4888f) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1e62dc598a3) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1c23646b8d5)) (.fork (leaf 0xf21dc33837) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xda1341680d)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x17627c4d893) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1021842c821) (leaf 0xc758723e)) (leaf 0x1fa2f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 1 7 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(bitC h 57 1 1 (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 6 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1ce19c31827) (leaf 0xd259d338))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1de3ac678af)) (.fork (leaf 0x1ba2744a81d) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x105e04262))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x1722dc1c837)) (.fork (leaf 0x17e2bc4782f) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1b635c698c3)) (.fork (leaf 0xfe1bc2782f) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x2023f4768dd)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1aa2644a893) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xea1742a815) (leaf 0xb2d5e2ba)) (leaf 0x1822e45b839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1d236464889)) (.fork (leaf 0x1d61ec3786b) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1822844e899) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x116a2b)) (.fork (leaf 0x19a2b44e88d) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1de39c578a7)) (.fork (leaf 0x1762d4598a3) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1be35c63897)) (.fork (leaf 0xfa1d439855) (leaf 0x12e82c))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x14620c11803)) (.fork (leaf 0x1da2b45588d) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1b627c4e89b) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xc357f2fc)) (leaf 0x17a2ec5689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(prev h 0 6 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(prev h 5 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ae33c648c7)) (.fork (leaf 0xf21a433849) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1e638c69873)) (.fork (leaf 0x13e25c4781f) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1fa3746a89d)) (.fork (leaf 0x15224444809) (leaf 0x133836))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x2023fc4087f)) (.fork (leaf 0x1622bc54831) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ba35462855)) (.fork (leaf 0x1e61ec3b873) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xa611421803) (leaf 0x87)) (.fork (leaf 0x1762b4558a3) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13a844))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xbbd702de)) (leaf 0x17e2ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ba3346284d)) (.fork (leaf 0x1da1b42682d) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1e63ac738e3)) (.fork (leaf 0x11518f) (leaf 0x13683c))) (.fork (.fork (leaf 0x10c153) (leaf 0x1da3ac668cb)) (leaf 0x1ee2dc598a7)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1f23646b899)) (.fork (leaf 0x1021e43b839) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xd214424809) (leaf 0x13e25c0f817)) (.fork (leaf 0x1de2c4578a7) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1422744d895) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0xcad8e240)) (leaf 0x1822fc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 3 3 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(bitC h 40 0 5 (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(inc h 7 5 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x17e2ec5783f)) (.fork (leaf 0xde1a433827) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1ba2844e895) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1b235464859)) (.fork (leaf 0xfa1ec3583b) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xd613425843) (leaf 0x14227c1081f)) (.fork (leaf 0x1de2c45782f) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ae354698c3)) (.fork (leaf 0xe21bc2782f) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1a224446889) (leaf 0x117e2844e))) (.fork (.fork (leaf 0xea15429845) (leaf 0x1ee3cc6b8d3)) (leaf 0x3d85f0b816e2984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1d61bc3686b) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x13623445883) (leaf 0x10d613424))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1822c4568a9) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1e61ec39853) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x73066)) (.fork (leaf 0x1762bc558a3) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1d239c728a9)) (.fork (leaf 0x1b22644b889) (leaf 0x125e44486))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x11d88a)) (leaf 0x3e85f0bc1762c84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 29 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1ca324628c3)) (.fork (leaf 0x1ce19c23827) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x2023c4778b1)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1c23746d89d)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1328b4))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xda1ac2684b)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e635c69853)) (.fork (leaf 0x1021c437831) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1622a452889) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1aa2d44e895) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xb5d64234)) (leaf 0x1f22e45a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1b63346588b)) (.fork (leaf 0x1d61ec3584b) (leaf 0x12781e))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1ea3545a875)) (.fork (leaf 0x1822844e821) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1e639c728e3)) (.fork (leaf 0x15e2444788b) (leaf 0x13583a))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1de3ac578ab)) (.fork (leaf 0x1762dc59893) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f81b) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xf21dc39867) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x101147) (leaf 0xba1340e80d)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1d638c5586b)) (.fork (leaf 0x1762744d81b) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xc658523e)) (leaf 0x1822f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 1 5 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 31] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 6 3 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x2023045f8a1)) (.fork (leaf 0xce18c23827) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1ba2f44e895) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1021f43d86d) (leaf 0x131832))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x1622bc1882f)) (.fork (leaf 0x15e29c4782f) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1e6354698c3)) (.fork (leaf 0xde19c2782f) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x10ea1b)) (.fork (leaf 0x16e2bc53827) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x13a2644a893) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xb1d5c2b6)) (leaf 0x1722dc5a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1b232462889)) (.fork (leaf 0xf61bc3584b) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x14227c4e821) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x13a2344580d) (leaf 0x110619268))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x16e2d459893) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1ae34c63897)) (.fork (leaf 0xf21d439855) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x102145) (leaf 0x11620c05803)) (.fork (leaf 0x1d62ec5588b) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1de3b4758cb)) (.fork (leaf 0x13e2744d88b) (leaf 0x12964b276))) (.fork (.fork (leaf 0x2b83703e0600ba1682a01c) (leaf 0xc2d7e23c)) (leaf 0x1fa2f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(prev h 0 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 42, 62, 14, 110] (by decide)),(inc h 5 3 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ca35462845)) (.fork (leaf 0xe21a433849) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1be2fc5089f) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ba3546689d)) (.fork (leaf 0x18628c41803) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x2023e440879)) (.fork (leaf 0x1822c4578a9) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ea3646a895)) (.fork (leaf 0x1e61d439853) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x85)) (.fork (leaf 0x15e2b45588b) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1ae27c4b893) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xb9d6c236)) (leaf 0x17e2ec5989b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1d636c6588b)) (.fork (leaf 0xe21b42682d) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1e6394718c3)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x11562326a))) (.fork (.fork (leaf 0x2a43482d0560a814c21012) (leaf 0x1ee39c6b8c7)) (leaf 0x1722dc59897)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1c23646b859)) (.fork (leaf 0x1ee1dc33837) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xd212422809) (leaf 0xea1541a815)) (.fork (leaf 0x17e2c4578a7) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xc9d8c240)) (leaf 0x1822fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 2 6 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 45, 33, 9, 105] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 91 [92, 89, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 7 3 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xde19c31827) (leaf 0x122814))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1e23bc758af)) (.fork (leaf 0x1ba2f45089d) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1101d9)) (.fork (leaf 0xf61cc3583b) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xba14426845) (leaf 0xee19c1b827)) (.fork (leaf 0x1de2bc5582f) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1b6354698c3)) (.fork (leaf 0xfe1bc3584f) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x10a13d) (leaf 0x2023e47b8e9)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1da3a4728c5)) (.fork (leaf 0x12e25449883) (leaf 0x118e2a452))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x1de3ac738e3)) (leaf 0x2f85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1181c7)) (.fork (leaf 0x1d61ec3686b) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x14227c4e899) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x10e615428))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x3603c0600b11582a048030) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1be3646b897)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x2402803004003004)) (.fork (leaf 0x1762bc5582b) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1e23a472869)) (.fork (leaf 0x1722844c889) (leaf 0x13b846))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xc0d7a2f2)) (leaf 0x1822f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(bitC h 29 0 4 (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 29 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(bitC h 34 1 5 (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(low h 88 [86, 84, 96, 72, 120, 24] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 4 6 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1ca31461845)) (.fork (leaf 0x398370680ce18823026) (leaf 0x124818))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ee3d479873)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x14622c41803) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xde14427847) (leaf 0x20238440861)) (.fork (leaf 0x1822c4578ad) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x1e61dc3a873) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x2023c470881)) (.fork (leaf 0x1d22e454889) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1d239c638a7)) (.fork (leaf 0x16e27c4c897) (leaf 0x1398c2))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xb7d68236)) (leaf 0x17a2ec5989b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1d636c678cb)) (.fork (leaf 0xfa1b43584d) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1f23dc798d7)) (.fork (leaf 0x16629451883) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1e63ac728e3)) (.fork (leaf 0x19e27c4788b) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1e62ec598a3) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1f23646b8d5)) (.fork (leaf 0xfe1dc39837) (leaf 0x12f82e))) (.fork (.fork (leaf 0xb212423809) (leaf 0xde13c1780f)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x17627c4d88b) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xc7d8830e)) (leaf 0x1fa2f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 2 2 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 6 6 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x19631c61883)) (.fork (leaf 0x1ce1dc37867) (leaf 0x123816))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1fe3bc738af)) (.fork (leaf 0x17a2744681d) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1021fc3d86f) (leaf 0x106605262))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x20230440841)) (.fork (leaf 0x1de2bc4782f) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1b635c69893)) (.fork (leaf 0x10116f) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x15229c52889) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1aa2744a893) (leaf 0x138840))) (.fork (.fork (leaf 0xea15422815) (leaf 0x11a804)) (leaf 0x1722dc54839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1b633c668cb)) (.fork (leaf 0x1d61bc3582b) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1422744c821) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x2023846f8d9)) (.fork (leaf 0x19a2744680d) (leaf 0x11161b268))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1622bc568ab)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xea1cc2a835) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x12222408809)) (.fork (leaf 0x1da2c45682d) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1b62744d893) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0xc4581300)) (leaf 0x17a2ec5683d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(prev h 5 6 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1d21e434867) (leaf 0x12589a))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1e634c59873)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x15226444809) (leaf 0x10c611266))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1822c457831) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1e61dc39863) (leaf 0x12c828))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x5602c)) (.fork (leaf 0x1762b45588b) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xbcd722e2)) (leaf 0x1762cc4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x19e32c6384f)) (.fork (leaf 0x10716d) (leaf 0x1288a0))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1d639c718a3)) (.fork (leaf 0x14224447889) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xb215429815) (leaf 0x1de3ac678cb)) (leaf 0x17e2dc53837)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1b235c4c859)) (.fork (leaf 0x1021e42c839) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1de2fc588af) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1da3ac728ad)) (.fork (leaf 0x13a26c4a81d) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xcbd9031e)) (leaf 0x17e2ec5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(prev h 3 5 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(bitC h 53 0 3 (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 7 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa9a21ac8a3054d10ce2ed8951123510be4248ac688570734156442794de29e456a442190061f1220fcac10ed229f43c2440d91520a9a204c34916460d12203c7691591028605085bf1581100e2678ac888030c1418082a0860f0c24183421791be085c47243f5958229fc3c243eb82ca10a21f4c6910e410f9e42188de87cb239c5bb88e487c713c426543e1927e252456a43d989e62a2c5604307860e0a821ebcac109e2027c11043d38d22260c33843c9823a047c15543c3958208a4587822487831a3c3488ac109e22b1a1d8c37306e20a821d1c34f06aa0aaa1d0cf631ee50bde17b8db8873b0bdc6db439785ee36d21c6c2f71b650e2e17b8db0858f0b1c6654385858e33221c0c2c7198d0de61638cc486ef0b1c66142d585aa32f21b0c2d519750d7e16a8cb886b30b5465b434d85aa32d216ec2dd193d0cfe16e8c9c86770b7464d433585ba3262199c2dd192d0cc60058c8e865f0bbc61c432d85de30da195c2ef18690ca61778c3286370b5c60b42e785ce301a18cc2e718090ba61748bf885e70ba45fb42cb97d20bcc1658bda862f0bcc5eb4315957615da189cab70ac1028e55c80a2862324645be891c861f211c4d942fd913a251c48b405b80b6015c405864085f7044c55e42f99b9e21246e842f79b5a00046d742f1811201fa175c985130e0a9a030c31f00c20c9a172cc0f1822025e04b8ac285bb324c1598c9485ab32c465981678d2e1a645608167158d0b1e65f82b719810b1663f8c7d160a314a160cc6701d231a2005c00b18f2319c63482c300160bb41778c79058230a461c8c4b00160bbc16b8c79058231ec62f8c6118a6311c61b82f7184d0b0e61e8b03187d0b066348c67183e2bec610400b85f20b141778c3b05da30b41758c1d05ce303417282c3058e0b5416e82c100163dc47b78b9c8017002c5d542c185822ee216ec2dd17850b5616a8bd0858f0b1c5f042c385862fc2172c2e517fd0b1617782ed05ae0b9c1748c4f18a230f461f8c39185230ac60f8c211832301c5fc82f105960b145ec8bdb17aa2f240ba8bc685e32fa45f18be501ee0bc217cc2ef05da0b5c6318c6518a60bd46258c3918560bde60b8c0f15ea304217acc53187a2bfc61f42f385e62f141578bc685e70b145e442f18c722af2177cc2f056a30c2176c2d705d6306a16bc2ed05de0b5c16582c517d62fb45f28bd917b62f545e48173178d0bbe1748bfa85db0b9c60442eb85d60ba41728bfc85d70b9c60542e997e6000c5fa42e798020ac460142e585860b5c5f742c3858e0b0c5ef42c785aa0b1c5e742d585ba0b545e042dd85ba0b947b78f6d17350b960058ba885bb0b045db42d785860b2c5ee42c3858e0b0c5e642c785aa0b1c5df42d585aa0b5c7b68f6b17310b5e0058ba685ab0b045da42cb85860b145e542c3858e0b0c5de42c7858e0b2c7b58f69172d0b2e0058ba4858f0b045d942c585862eec16282c71ece3d945c942c780162e82162c2c1175d0b0e16182c51ed23d9c5ca42c580162e8a161cbb105832ae45d6400b956a2e7a004c0091676002a15fc0091672002a15ec009166e002a15dc009166a002a15cc009165e002a003c009163e002a002c00515ca001a15bc00515c6001a15ac00515c2001a001c00515be001a000c00115ba000a159c00115b6000a158c00115b2000a157c00115ae000a156cabb156e2b42155cab9156a2b3a153cab715762b32150cab515722b2a147c00b155a0022146caa700150a2e551800a850f2a6c00542739526002a12dca8d001509464ae800a8477216c003422b90b2001a10fc855000d085e4298006840f20840014201902e002a0fcc6af000d07ae356800683d31aac00341e78d4e001a0ecc6a5000d075e351800683ab1a7c00341d38cde000a0e8c66d0005073e2e98006839b174400341cb8b9e001a0dcc5c9000d06de2e38006836b171400341b38b86001a0d8c589000d06ae2c28006832f160c003417f8b02001a0bec57f000d05ee2be800682f3152c00141778a92000a0bac547000505ce2a2800282e3001c2a1800482df001c2a0800482db001c29f800482d7001c29e800482d3001c29d800482a7000c29b8000829b000c29a80008287000c29980008283000c2988000827f000c2978000827b000c29680008277149400441278a420022092c5190011048627f8008823713f4004410989f20022082c2f9000903ce17a800481df0bcc00240eb85e20012073c2ef0009037e163800081bb0b1400040db8582000206cc2bf0001035e15e800081a70aec00040cd85560022065c17f000902de0bd8004816b05dc00240b382ea0012058c171000902be0b78004815b050c00040ab82820002054c13f0001029e09d8000812b02dc002407d816a001203dc0b3000901e6058800480ef02bc0024075815a0012038c0ab000901be054800480db029c002406b80fa0002034c07b0001019e03c800080cb01d4000406380e20012030c06d0009013e0358004808b018c002402f80c20012016c02f000100ae0168000805300ac0004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0xd6e2518abc83830acc1e940a3890a0aec21b835b095501a603480a1014506fe55f81bf16120702089c113022d02e615a80b889a7134c56444cb89962b22214c429158d19be3c68ac08cdb1e2c560466b8f0e2b021d3c3a7158519a600088248ccf267c5624663936a2b1a330c9bd158d19764db8ac68cb70af454a465993662b1a28dc9bb158d0afe15f851a859300041644145856605121d2c3a515850ea61d48ac287570eac56143af875e2b0a1f6c2b907d90eb61d68ac28c970ac403f4649855e00c217fc00505fd10c62188ac683030adc0c041c5838a2afa323c1bf157d01ce0018072837706ec55f41c383862afa322c2b30ce1088e1118ac0844b08945604227844e2b02321c9a1158919064d18ac48c7f2694562463d857e2a7231cca47159118de0048aa88c672904564463193362b12312ca49159118665228ac88c2b290c564411182222af2087c10f157913362668ac88c1b191c55e4595856216522f0c64b1579149e3208abc8877192455e433b8c8a2af2195c0090a4d0ba621b843b15a50b0e117824b0969030619d80c1190e0b1463e8c7f1912195c6348c6d18ae0ba461e85e7187d03062f0832b18d2319c161832b18ce178406082e918b23104194857f05ca0c6417985a1062e2f4c5748bd48587314c62b82c305d1030661e80c1187d182614d826a8c0f35f42a18d7a8c0739c427c8e728c031f0c5b287c6837b06f455f45ff86160c3415045fd922e2de448e4115822a2af22fdca1513e22dec4f545a18b422f9a195c32b18e116362c68f368beb163479a45e1865631ca172c2e5182515fe2bf8c228bbb28344f845d5807e018c19045d19e223c4c2e88499158d174e24a848515a517467888a171e250d5e71083571c45173e6a887971aa517366a8879b1aa5172e403894d0b9318fc08845c7813e17164a58abc8b8724cc27f891910ce0a9a077c31f01de0c822e0c74303ea0ab42dfc005055516f66c988071b2116ae6af8d611aa2354c6a28b1b1a7916a63c28ac08b4f200c3e045a58be61f022d1c32715ce0c8a2b1c1630ffa2b021f1c3e31591153e560822d044d10b6248818908d50d8e54b8562866316ec320432d89962b2218dc6950e410bd650a83e885df0ee456142ed8ae615d41a342dd8daa1b5c15342d7885a2b1a16ac2af0a9d0b1e36886c9054d05460a88abe858327f44ba855a81c738841b18e228017168c2d282c705aa0b9c65782dd065a0c6c00582d705da0bbc6478c7d192230f417a80e3187e31fc2fd8c1081c7305c61582c1187e30f463f8c7d183e3084071863115790b0661c8c27186e313462f82c118e90c6e18d8c4706620b1462d432d86620b141968c5f18ee002c64845a58b1233622d1cceb19b90cfe2c48cd685cf0cfc2d1832b18ee0b9c1968c608b4732341958c7118ce31a46458c7f160e31f2195c2e718ba316c17a82e98596310a173c2cb06363122165c32b0b46169417382e90b420b2a2d2c2e51829168e2bf8c248b43168455e8be50aea2f8a2d0cbe300be2f922cfcd9f000e36822cdcddd000a377a2c9cdeb10f237b22c8cea1129a3a7a2c7cabf1e0e11ec784458d958a3ccc2708f308b173d4c15f8f54865f3d6c0048f5c865b0c6c626832f0afe0bb4614431b865a162c172831a8b1715fc6134589999a1b6466742f99ba2373c17c82e3158d161e118820d0b0b0244561422184422b022c1c40d054e21ac48b4581959210e42068a408aff307c0508c208afb31f463f86650cbe0ab220fcac10d2a1ff420f457793e22dfc4f6456582ce02843c082208ac30fa4153436f83ee2b4a1b4c36f06d20aaa2afcac102ba1492114c2291581157603680710415156e4f68b6713e515662708ac489a313445644555957a17cc2a9c8030c8115361d182ab00a210222a5cac914f625ec5204549957e064423981be8a8f25c44b982a689c329542708ac88a5b2af4322852d0a8b1944156454385062afa236c46d08de2b4a2a0caf7041d14fe55f814f03ba070a29ec22f029e084229dc3c9055600f407044e389c608cc106453982c6088229bc86d10e60a9a29ac0c3018a0a82299c3ff07fa0a82298c34706962bb44ac8abc8a5f0014090811b05fd14b655e864503661902295c3a3064114a64ce8ac48a4b08bc113452384420894058852184620aaa28fc6610cc62b5228ec9c7138627044e282ad0cb6197456a45199dce2724774451783822c4c0dd45158cce19a456a4513815e0aaa206c8ab081914463b387650a03218415344a7894e26f227fc8a910c2246227ec5db124513ee3ce879915a913e647f88f9055913d64bf897d054d13ce6838d1a89d7354411a8d52822f045c55e44d987b62b4a267cf1b05763c7208cc11915790f964a583e482272af457c8112814302842de8abc8983391472d44bf9d560ae475644ad9e7a12b225bcb2d09a512d63c78ac0895f12441a2445388a63d1a256c4531e8912a64e189c115a9129e53b8a6d15a912964dc8ac68943128432344a38bfa181c24f84a19682192224fc5fd0c0e191a24ec48b068d112e2258ac088ff17542ca447d89220d1a23ac4df09a1119e3ad8670887f2a1c21f44658bca247222ec8fb15a9114e7a082bd1e8510ce499885f086511363b8876f054d112e53e843f8d2a1e1221ac8a5086910f655e86030c1e191a21cc76d0ed6)) (q (ReplayFast.packedGroup 6 0x5f429345b58ca6195456a45af957a193c2d7860c809700cc0258648886f16d421b47cf908e26fa3dbc2df05910f3e1e78ac28f6b00e4324421f843e19621aec35d05551ebe27884d485e716ec46f42cb9aa21e7c6a942c585960b1417947ad9c561eae7008e148f433b9c4ea8ee883cb34040f28d0283d71a2c28d81eb0e4d0b5e56382d7164610c23cecec91db51e1e18d86950f0d1e6e68087431a051e666938d2e83d32b04344872703d212d23cacac10d1219bc0f487268cdb35443d18d5283af19b40eb85a88f1f027405c478d9a021cec681478b94f613dc56347898d2a285418d878782fe1c9a09cc573157904de09b813905551e1632282a68f0739a473d40818102192a3c0cdbb05a636f2170c2e105911dfe50a831a8ef73b7c778477985de0aaa3bbc69f0b22114c350833f095a0e123baca190c6d1dce3ca82ac885734bc6a24217957a16ec4728217085618323b0cabd12aa2af42dd85730a4d1d662ce85948e9b07e40ec866e8e972af432785b10c191d26564874789be13323a0c5b70b291cf6241846a8e732b0434a85bb150e16a2169c2d315851cde4938935095119c641786708e6b11cc021831e8e67088c58682248e632afc07787010c8d1cbe2a1826f0f8d1cb636586c7054d1cae0c682a08e530a6413543fb93122b241fd8981158d05860a5816102891c6e0a5818302891c663668a1b13d508ae320822b0a511c4e4b4896b054d1c3e4e289c705591c360c48abe8e172afc0f0803f037d138626f84e10c291c2656484df09a11c1e56184df01160e9a23ac47515911c161fc83f705411c060ee81e1055513862708ac48dfb2afc13f814b0379067601b819d0c911bee4bb8979054d1bde43b89168de7052c10446f1879e2b0a377c6cb0bf21f02376c16308511bae7638edc8dd33b1c76c438d9d763a5c1c646a79cea3a1234ece4f1ccd1a6e7278e608d2f389c71e46839bfa38422cfcdfd1c2d164e2cf85928d03355c6b5467f9aae35c233dcd2b1a8119de6958d468b13162468d438b99c233e2199c33319e50d666708cf286330be434e8e2885f30be434d8e1285f30be418c83590716370a17cc2f91bfd0c662e083190d2e360a2e0c58f0d0635b22c7c58d0d0235622c6c58b0cfe350a2c5c58b0cf634b22c5c5890cee34722c4c3770b1234221bbc33306ee33d2178c2b100260ec41784333869a0ccc6714031801e00341578057080200c22bdc73b03da1702233c6c712d60acc348867908cd0aa64ad857a814b0aa405242cb85961a9a179c2cb18da0bcc2c78c84869b0b2c1a6858b18dd133e267858c8d47133c351469f8d3e1a8a373cee51ded1b967718ef68dc73b9477a46e19dc63bd236fcec11da51b767608ed08db73a3c1ce46d99cde3a02362ce6d1d011b0e7378e7e8d8339b473f46bf9c8a397235ece1d1c651aee70f8e328d73387c71a46b7870238222cdc59b1c111ad62cd8e0a85ef35dc17b46b39af20bda34ccd790d311ac66a78d628d5f35346b146ad9a9e3592355cd231a6d002e0058d148d53002c68946a798da0d32165c6a705963112353cc4118b10cbe7a5832e870b3d2419743619e963d3a19fcf491e9d03060608cfc862f030467d400b8182002c67f42e7862e3392060c6a7067e0e141b080c105ce32b2353c31719d11a9618b8ce6865f3d3419744539e7e114a2c6cf2f0b191a8e796858c8beb3cac2fa46a19e5217d2267cf05099d1a7e78184ce8b433c042d045919dfe16822bfcefb0afd0e7674e839c872f3a6c1cb44bf9d3212fc2c88ea4897f12fc758469d9c1e1a6e17c8dfa8703372c1c0459b9b9a0e021bccdc906f10d7e6e2835e8b2737041ac42f98716164c2cd8dbf05f2374a2cdc59b1bc1164e2c98dee85ef363417b46999b1e0bda19acd8b066916f66c4833486533614194459f9b020c621c5c6970716167c6bf85bd1b29167e2cf8da28d2f35a4341cd550d0334fc33fcd290cf7346433bcd050b1333c41bbc33319bd0d3664182f28667163c2c48377069a329464083328b131624668458f98d6162e6208c5485cb2f5417243a197a60b92197c3a1065e162c7ac432f865e3d821d0c3a10b1e162c7ab458f865e3d7a267c4cf1e32163c78744cf899e3c8a2d0c5a11e2e163c78645a1899e3c822bfc57f1e2a163c785457f899e3c7a1cec39d0b223aa21cec4bf1d690e5e1cb85911d4d0e5e25f8eb2871b0e342c88ea2871b12fc757438187020e3417c8dda871b166c6f443818b2637da1bcc37907020be46ec43818b36379a1bcc5931be90d7e1af837905f2375a1bcc59b1bc90d7e2c98df286b30d641af82f91ba90d7e2cd8de286b3164c6f842f785ee0d642de8d9c86b3167c6d54335873a0cd42de8d9a866b167c6d44329872e0ca42de8d988653167c6d34319871a0c642de8d968633167c6d24317862e0e040608ca906bd0c5e2c48cd485e70bcc1bc8359066a329a179c58919a50b96194857f05ca0c6417983170b4119d64bc86790ec219121efcac31d260f3c74a41a792b20f7c55e41a5834a069c05b852a8a47148c560407f8562027c03f4671800221ac42088248a830ac4043807e8a4b200c2d2451f893227c228ec2b10176027c03f44ab845e053c2a0853c89470ac403f449f95820564292447f9382270c28f851c801300245544437856211fa1e9c49f1579) (q (ReplayFast.packedGroup 6 0xa9a44bc2b3028a20fc0b388970ac62b0415385b90b5118c60a8863085f7179417d48958ed2212653f8a4a85f72124007850f0966131426388a305662124206850f0966131417d814b157d0bee55f818d112a2afc51a82fb11262b0a44ac8a90ed228e444a48a9957e06341ca8a4a9147228c4438395115122ae18886f1075d22a6159840d157e22a430082830faa082404b88ab028a059c0b18ac7142a146a455cac111560a9c1d786f110ea2462455c5b90b2922a63b488949147063455f4895912a2b02449cabf031a11cc16882ab07221802430c1c3009e144a424c50f098a212451a8a2f157e052c0c6889510c22b02424c4c511260acc2628a39147e223455f814b1091224e55f818d0296227444948998ffe16a244bc5630ddd22560a28167107e2b1c50a851a91270e5452544af80ba12ba448c6f1123120760d3894b103a2af2424c76915820c0c23488490df5223e563866116b61972446c13d0b05003e0078ac29093051441f816702aa2b1c28d865d0746288c42485309117063455f488980a2044a443c14b157d221655f8473019914ae3f280030555113e56383450692124c1fac8490cb10e3e3b48a7d1495033602181bc80c30c0c295400f8bca003c22c80610a1e140c28484b3098a12ec066800f08ae116422780610a1e12cc262838f007e2afa1c7c2b307ea0e3c3b886a4871f22742e18355071d033606683f50d49220642186688293294c52540cd8ebe1da40a48ac105560edc1d9848315a6033411680a70415160e17e894710e2160a007c44f00c2143c25984c50976131c181800e90ff2b041138af9044521f602e8abc829305240a280b1041521ee0a5827f0411003e44e800f10ca2112007cabf031a2274007887b001e2afc0c682b310fa21dc4f482a7089a17dc1fa87c290fb2afc0c68b21001e21f444e87710ebe11342f286fb05ba0bf40d3894b02962af40a2820b0aae02c41d1487d87ea1a9243dc87b10ee27a42f2844d07ea1f0a422c5e50ddb24cc48c43f5957e052c2a1814507ea0822007cabf031a22744c2887510f60b4c1688669108621143768ac708522b040ab80a70ed20aac1c8800e90f7179448c86f1074d21ce1e687348ddb210c42286ed158d1bee48b86f70df50e3e190838f064521b643b86fb90ea11321fac0ab07e903363af87691582153c11680cd0419113e2398abe87eb2b14053816714a61d7c44e83951496259c563856302c60fd456085b90dde1bea030c44f00c21794499889d10ca2462430c7fd0ddd0e5653f8a7b0729217e4b38a7b14950e4655f854307210e56563883f15810e460a5804e80c3143c25984c509760c0c1c88395064e018408282ab0fc7179442f875f0ed22b040a4822f02aa083c0a286cf0fe21f8a42fc2fb157d1f8e2a187c485f706340a38145016218043ea87e3041d043e0ab818d0289004e17d806f021d003e007801310be1c140a2485f8ac61b343e445ed8bda1d0242ecac90f16227430c485b94fa18ca0facd011a0607b40fa82aa8a8b193c2a24859837a02cc323485788e62afa42acabd06762d1c21d48539266246a428c209016a0832427c2d1064d21360a4815702891fe643786da8e1300e40c781bc89a72b2426983ff0e11134e56484df09a51c261d887088fe3201c3fe82268eef137c1d346db92a217cc48b44218be61082352c5e50c010e861d087f08ba317443bb43df87be1b6a1c6c7f907be0e322bfc5d10afd12fe1ef84be8b270e84352458f8f02164a1afc78106bd0b961d082e50b1e35c21bcc78106f11ade3c086b685cf0e8417340c18742030217cc3a10f020b9417c458d87420b942c6431985ca0e843c083191c790cce17283a1066517061d082e50b8116261d082e50b110dde1d082e506ed0d361d082e506990b161d082e50589162e1d082e50b16351a355c00b0d551a7e2e8869e899f174426746a38ba21a8a2d0c5d10b4116462e885908dbf1fe436f46dd8ff21b721cbc3df072d0e761ef8e910739212e3fc8ebc90831fe475f483f82c605120ccc7d51061013e0de804f038506560ca8199054120ee5638165044d175e2eb86d105a920e62758d5e906f27dc4fd8ad4906b2af40b585690a5920ce40f83ed15a520c640186cd0f991a664f387c28b3735441278d52866b1e041ef87f90ba22b0469e84eb0cf6356c33f8d75066a1a641bc859b1c0a1af470c84c11c5e1b0472186db1cae1b7473486e11cf61a7c7458453072e1fcc75f84ad1d9a1a8476f8ef10b21147e28f89f1142a2b1a417cac90ed229fc319482d8ed22b02414cac114fa1a54337482798fe195c63e48259de23bcc28c8ed71db5208e77387e51dd1208640f83208aaf0c841a2855700be0b5240fc35106a62b4a40ec231045e153440dc3a305b60d2a40cc08d0462084240bc3571c5d20561ab8e2a9027114c35084ad0fe51fee4e48443158d1aa602d8648862f27f44f9400b87421aa418b8cef0ff61fc40054317862e002a3fdc1e519b51fe675b83fb1d710e86650815119450b9655f83a1008e0b923f9cf51065d1fc617380c08fdf02fc0c787d88fd706443f4c48b08d51f9e0c781748067013401986488fcb27544e982ac8fbf0a9c16387dd8be215b416a421f843e146a3edc5ed0be20a9a3ecc05702e91f5e4b78a4a82eb00d4324417382ea05cc29347d38c1a) (ReplayFast.packedGroup 6 0xde42cd84b1161201dc03d86a91ab635bc194835f1c0e386435586b10d661ad403582a100022af41d88e491cbe3b0c03683bf0042006471c84b91e723a0c2638f2706ae1af426086c107be1b7406c80fd0a4622e477c8865102d03662ae8abf1d863a0c0a58e5f077e0ec472488a11c72094c70686071a4e345c1d08d211a661fcc66e805b123221e40ba858519de30fc48e894b18d20b141ac8d0d1a3e34bc6a58457067a35cc2de859b0d561ac435983790d6a0d5c35e84c10d820f7c36e806b054203640008abd034e12c4584806d00ee12e479c84c71e4e004c2e5834108b6383477c886510ee1b346fc87c11c0a230c70c8d3d1a8a23a240bc8171bf2380245cc50f10671ff443b86cd11d51aa63f98d271a8a19dc69d8589118a023462945859142016c48e858500b61aa4450894b12391aa602e88a10962157455f8b0900ee01b402d88ef09721ccc48c891d034e004c47686cd0f8116164a58abc82eb0b9c61f8cf7071633bc162834d18ce314c47f8057017a061c0ba43a199ba0e841738abf1a1e34440f28cef19ed097e1bb858909e60794677405b9a2e349c355859b0962157455f8b090b0e34ec3578585041a0914126824f15821bc41298e0d1d8601ec03b8cdd07420b9c0a58c3f077e1fcc30388a11c7212e479c8e83098e3c9c26189331bf22b0c72583a506ae0dcc1b883b105a6397c20082af0072016c284850304ad016e77c825f0a0a142c446881f064206bc23b8d0110662b4c68781a707b6348455e8c671a6616ec1628d4900b61aa41c58d5f07220cf468586b31ae6314c68f86b70b7a0ddc69786bd06f213cc6a284c11c0a19ec6ad86c11c3219fc34083df0652163c36e835f1c06205a12fcac1158a1b343fe87c10ece1d944618547112e21d44f58669142a0b8c56384991171095e239881f03e5094e4a3886f116d004e12f825704a6004a12fc07700da044412f8116877f0efc561490182960ec2474cd5b1ade23a247fc3b11585046655e811515da0462036c06d00e2083247dc86b10e2230a479ce7711e3212c74384be91df247402e85ca91db21dc43a88c291d7230c3e048e986520d7c70088168e67008400c8ac10a42027439948e7939e3ba2094c1290cae2af203dc07b012a083203bc07700fa0832466c02100322b0414d852291931ffc3e648c790f2207c19348c58042006429080b9013a1712461c7670eca0a9a40bcec31c1a205c1ab8e151c8638ac72b8e411cd2394c73d8e651d1639dc1cb8e87108212fc766884b0dcd2096010801f003214842ea4431814216ec21843bf9ce20efc73947f398fe31f4094882715791b9e5628ec31d923b84373869f08a61fcc25686a1104a1642460c8a11296245a2aec55d157d150e2a188bf8f8a2db43e148bd90de19c245dc2d30cd122e621488d911b6059c33546a79c422cac711438d8d4e0e322aec5e50ab922de45089168abb12c42ae84b9116e01e4107826f05061b3445948b789620824105823115820a0c137860116da1b343e248b590ea0b72459c7c50f86201c5b6822491632114280c8670a0122be55e89510a4d22b636a897f13d5071655f81c515d6070a455c7c1169e1f22454c6c9142a25fc4f848978b9a0a9c43a89168eaf1d5c2dc87588bd317a461f82c518d2319c41380bf18a60d32187ca13061d224e2ef859d0eae16aa446c18b031e0a82445ca15058e27aa082c1050555215e1048079041d1f8e5608d3b0b9e1e3e6a28d5a8ddb17a4376467192422d4448b4009902200222eac3c90f1d14861178520886302e41188ac081d710a40758430887f10fc56045cd9136227c15345c390ea226c48c45ab913e16e42ca44ff9aa2354c2e687a515a912861b88459859e0c043db44579ac216ac69d8d44889f1c3c28d4445913a252c2fe442f89422af21fac1a7113a17f21c8c2a10a6a1922165c2cb0cda0ab219ec2691acd0bee55f82750c8d0b8e171842e83e70c8c590832083df07bc0f98ad2851b02ec05e82a0801f003c14641cd81de0732146c14b157d07362ea82aa83671bc448e40ab90823b32007c00f157e09fc020cabf031a2212017c4ff1232219c226400f801e052c55f400f898a12cc17d84c70976143c007828d147e17945628a39112e1f8c19e84c709761314287800f09660bec44b828d147228fc3b48ac1158a00bc04b8563158500be017883f031a2afa017c76915821794159888b0556000c22c8ac70ce200bc0c68abe805f179415987710b860c0c1d1814502ce0fd405581670746222c15585e508ae11145618b2107220184020802f0c5e113c0d981cd034e239219ec8ab067a063455f433d8bca0acc3b885c307460c0c3b48ac1028a20fc0b38ac71392215c19383230de211940d3844f005e0aac17f833d07eb2b1c37d8a1507ea14c2338c671111a1132445c2d1158511663f2870f158e20fc0b184590861158e59083aa872b058c16b428d958a179414686f1075e2b0c3f18892851b22a444385631116051444b87d10fc20e5444e828c872b222c15986ef081a0e5452545638bca222c0a28a33149e158c56185e50de20ebc3f188928ac7246445487d1051a27a43e0428d88ca158c1468ac7127e12a2454c5e50c01110622089c9158d225e44b888685f7143c26282fb110e225e51e8a37158a222c4bb8967112e2b1a451c5f90bee)))) (q (q (ReplayFast.packedGroup 6 0x27e605b820e93cb110415a87e493c7001c569463182a2199c5c5863093bf3574693867a8f2b27743ca40cd9282033455f49dd81262b0a4a8c95113b321bc48d467f8cfe0ca24ebc94113d9181e5648a530c0d2756592831c93a718645c6894c82af055c0a3c14702891a9e3538e0c939f273c5638f3915123cea4e7cf3909ee3cea4e6ce37114238e222bcd4b08ad1e5e564897b0c71093e3158b3f0c5d09063cb82411581092e127824b055520e65608d3d1a9220e24e5c03f0641270e19d860b05a9270601f835503e526f601f806090e302ac76f486b90d621c4153472b83261caa4ddc4ab136926e6340858e808f011c55f49b78606207c5698483069526d629082ab012208424d9c9a9157e07d43f9825e9363349c2758d2f0f1d26b614d819104ea02fc287826a8eeb254c3ba48e391c62e144704669854e173433449ab8a4208a21a6c34d135330f42f38c3e934f34c46a28994934b217470c49a38eb61d7415342458746091440f434d869a0b144138c688c8b1b5432244a5894a2ddc28d47399582202c39c49a18faa18024cfc75f0c010da671083691c4526761948d5b1add02b605682208f031a544df43298f020ca22c7c7810b1d16f63c085bc8d671e0435942f78f020bda17cc78105f10c663c0831890cf156431244db879a2b0a187c3d9061d0afe26d82be8a23219c2884849913a21224cdc06704411ca6137872893332b2444e86328ff717643ea87cc8f33357c22b85cf0f311e562ac8a530411110622087fb055507a656081e916961e524cac4eb1ab514ae3fd852a8ec31d844058abc89bb137415f4663958e19645c4866286bb202c34a879081c7388471180e306b92636017876f1145262e141862693130014156452b888214aa4c2c08d01c102c6560829b044a02c41104983812e189a4c0c44d10bd20960468824863715b418d497f8e1e20f4330497984de215a466c09d119925de0b3887e92eb08cc1168ad292db027408c4963802e004447f496186e22b0a2f8c8770be1257e560822f02ba21fa28fc48b0a3d25761a58aed068d256e24b805d068125663eb8ac4929f1a4c32243eb87d62b1a2f8c5f11205111e24c844713e10fae24b83ea929b2b244538632928311ec55f47819afa0a0c6bd40c18f02030449e8cf681830304687493d9a02340c58b8cee927715641d5493987e620fa49bc6cd115524be049827f0411124e249848b0a3524b6270892b92de2b12494c5bb0fa51b3e3fe86cf0f810fae56384f107d524964328965142a27f44fa474795920ec43a342f183260bc22f5c5eb0bde0a9a0f1c1e303be2b4a490c2ab0a42024448fc07700f601b405c491599ba0e2c55f8d0b1a1a0794677835892272a0c31b490f957e053c0f681c291eb0b1c390445d91ea11722bac20f10ae02dc1d1405f8aea017c55e490d958e1a5450a86589217011c16a490981260822483ca4d15a90c6e405831a920b2bdc1084903913a252c48b48ef9aa2092c6a943af95860eb457b83ae91db139415f48e990ea21dc21c46b194b6196a356c6b10d5a35446a98d491a7a2c6c69d484190ee27b20dcc6290372189a410c27104d52076564861516de1892236c46d10411b7e56284a915aa296c33346dd928e20721cec39d0dbd0d7e1ce86dc86530ca41af47818182344236fc8410dbd0e064208ece86f30de43c083811c15231e1bc8e0690bb0de470243979d1a0e5a24cc499142a2b1a27bca8b09ee2b02141c283157d20ee0a0813d10ee222a2eac0210ba906662ec819883d707ac563430f861e2b1a004ca19001120d6278885c821f051c08747d994fe2b0453d878b1075172e0b4883485e302f43ec4161830605820cec3090339003600682f086170c2c2e544a187ee12822f6c89f0bd91f9e06287e68717164c1c548b985660a820bac1751581212e0b3869504520a6c560481790ee21d415346b594f61892129c30308da0afc12946a994fe1862324c3f107e60a82303c75f0c29175e56485330999172e1f887b68b0b3a2c1cb455d87f625ec266454780b2192225fc479057d12e64328ad308ee231a258c4f5130e2b1c2788ac887bf19e432243a192f62b2219ec56d0bad094e40f832682eb0a6c1e14117907a1e2415641158e0a2b1a07ec0c701920a8206cc5470ab5016e1ef86dc80272afc2ae88a100b6246448e84b1161201ec03b887501fa228402d80d9123a069c258894b157a015c00940fd90662b044628091158503662c28cef0fe62afc66e855d0296094c450805b123221e40ba859b1a2e349c35583a11a4234cc358891d034e383476184b1161201ec0368077187e0efc3038e3909723ce474184c71e4e0ec472f8e49129631a416283591a1a347c6978d4b08ae1acc3548d5b01b235d408a85bd06f21ad419e84b10aba2afc584806d1142016c48e894b034e01dc06c8115100e2af408b805f0b0a246401080190972143c43a89e913be20cc07e8720867b3be44328df906ae381435e8e19098238bc3608e4307be395c36e8e691cf63a2c1cb88411d9a1b9c42584bf1d0e39dc7328e531c8238ac70a8e0106be0ca46b782631acd03f656081670a4221fa06cc2531c1a181c6938d170742348469987f3157e33742ae814b1142016c48c887902ea16146778c3f123a252c63482c506b2343468f8d2f1a96115c19e8d730b7a) (q (ReplayFast.packedGroup 6 0x832342c9730eca19cc342864495f31d4c3fd438f92ce0e3a57acac7150e211c3314af180a201ca54dcd271a5e19dc54d4205957e09fc1028884951739ac73d41f19a0207c468144ad9dda12b21b5c75313bd0d964a585f3123909164ba836b06c9090e1228243103d285e04e8522941b2b0415183d69417179443b887514751cee5458d008317062c546452b9dce14ac77446e79a021cec68146b39ca61b9a21bc14d027a10da1bcc6b306f10bde17b83788d6f1acc35b445385ee1ada1b0c45306c10cfe229833e8d7f282c35f4a07941639624e9ca0b1cad03060608a168b7b35d42de49819a1a283243ec0bf15e11f7e44e898088f7205c3ef41bd88f606f2419c9d315910c3e278830e9023251c0d3894b10fa0d123f1c8751065175600f85d4833b25ac0ce4031817a00c23bac8110ee918c63188ac4894b129456344479282111a087c3f3021d0c5602f83148beb17d43f144b1828604fc258418f831e281a579cac10ece16e43fe843e91132af408f888895e309d45514aed8d262262574c0870a39045e3fe8ac7150e045a44ccac10b762262573cac7138e1a1c2524ae585b20b22571c28304ea1f0a03fc08b00fd020e04c808295c32b1c252866115121592394c1850e512b7e0c3818305411b9e73d8e650dcd2b7670c8e2e95b71f843e884a8959b236c5664ad990de27aa56bc7fd0ea61f32568c22100e2089a567ca81087129b65368abe934f356c33f45f58bea269a566c8dd0cc10d961b285209597397c7324abb8fea20da502c2ad000a2aca194cabd02d62812172c2e506512ae64a5891c956f2af42dd8ac7150e16bc30687d30e1e1294330868d156b20f42a24ab38956137c49048bd8bbe178c153467587460aac16c834883d7251c45e411783d6045a2f0c6910ce914b655e85450bc214b2558c6c11cd2016c73d85850ba33b545638ac51d8614642e8456f8dc215ba557c4f30ced13f6432894b09f91f6e4a587db12392ab61d18324955725945624aa994e220da4becac7150e210c4be890c954f16dc2174915922a283250ece2d14392a962ec8a44954722343044aa18bee205a519c6cd146517d62c78d5a8aff00fc18e44cf87461dea097cc7f025e31f2256c4cf0afe114c2fa8361095a0cba503c0c9140d2a7e14f826a8d03078403945cf8bca1f1a099c1310265163e2e78d3c84831a042c7423d847a0902549c5cb055926a601c8322932b265456045a590de2a521efc7ff0b49077e0ef83de8eab0e0476f468194d21a020cec75503391a5e6298cdd152613cc00289a88c4f37e470683570d2d065e0cb8626953b38545414293852609aa54dc7e309d6356a01ac03505410a5656082950a9d2a666b985bc88833b9c2208ee88f8f1d4c3ea87c6820b018c0824a979a16283254ac9ef171627aa495c941125627c2549cc5319ba2afc279825f0f1a15f2548c34f109d2a3e4ba820c951b052c41f46e78b0a39dc05588f10dcd2a2e2bd8d02950738ac50e42fb80860bea448c891063d0d961b2897485ff0d3c17f4a778ed222aa53ac9f70b6929ce1058b09041929b60a58a6494d713cc6984a6989e619ea2b0c2c70ac1299e7158a1d1ca5205640a8a1c94cb2afc13781850389298e5118a5f800a0b2a52ecd011a0607d415a873a8fc734c43f149df8ffa24da384c709157d1ed620087b505411f8e69d87e31a8a277a52ccd6f0651295e15583a305fd020e041864a94ab00fc1aa832294a325044f8413382662b4a18bc965062d137614084dc8f5b1eb450e477b864e2bac19245eb93f62b1c41b84a914e6146a2e0c5c10b1d174637080ab0adf1dec2e843df84fa191a0cec69307bd015602a80bd033900de2f582a70ade0b52018c03700610f5614283d509b9291e05f82710c11291640185a716d21f12521cac10ffa1b34563897b0ed2290a34bc6830d2d290e5608ac7087e16cc08bcac7150e045c4864439900a18da21bc439086d290604e82aa947f11344184a3d95aa1fd418c4a3b9346268251cc3cf037128de5388ad494671ff43e64a318566205a517c26f0a85065e0cb862a945b25d443f47ad9c1a37e41ab87ac8ae315c416a48138b42204a515c0970421090612082aa9453337412f48159c1a380c70a88148e87255c31b4155895219820a3c155028d1cee39d8743055924e60a58938944f1e2c2788624944b0a0c4ff4a239aa2092c6a94a058a8a172c2b485e196921782391c1670363052c0a241ab92ca1a2a0bdc17d0c5a05ec0d5872282fb05f40d88722849f093c502862a941303f455e4a03958e282415349cf94062b1a350c6a109592736247881e93670a0c13787c29353345c4d9425f9a2e26a412f46e7939e1b9a19ac9cd139e0cd22e8c9cf0ba11a5e4e6869685cb26a468b82e48d7f273435f44c1939a13022c6c9a91a2e1632199c9a9066517064d48d170b8116264d48d170b110dde4d48376858b26a416244f39a2e13ca2c5cd171352162a355cd170d55002e68b800b1a4634e2229c9cf08a512b64e784ac943b27347204a179a2e3482506cd171a3d282e4e68e42837b011c0de4a0989ea1a4c32c4793908e1982345cac70d16271c25247738f261dca503c039006128161e7831e94072a1c48643198bca1f3217ccd17139a26a417c86970d4e0c62409c9cf0d46204a500c4eb1a7527fe55f814f038a) (ReplayFast.packedGroup 6 0xd22259c1a7113a19c220fc807053e0a8c41688aa87cf27f42ad439584e2137c484436d89be21421b3c8f711fa2b52188cac709e20e52170c9650ac509ee4158880838f259c56240af92be02ba0e0c76f038106fe13d8247041905263af8148815f0c0c057400f801e2afa03ac95f00e902be24580758a9a00745b24063803201d4291401592960f9a007cac5060606fc25982e100c629cc057850f0bca26342398015098e140c28483a715721bc4007889d1232090c4d482a1056218043b78816837f12cc170806314e602bc23485e516c2263426385030a121f843e88a2515860ea41d38ab9078a1bc444e812108e60c4448e81a714aa090c15580e7129224fc4ae89b70932122c1168ac712ce107c2548acc80c72b0c234850f16c2263423982e1002a12cc25d85030a12022c048800f054200e40f9834f00720244239836d1582091443f81bf00c6144a057c46916c2263423982e1002a12cc25d85030a120d9c561808b1642024400782a100720c840578473007202442f287690ffa06fc39781c7039902be560824510fe06fc05781cc86cf0b8425985030a1229cc12184b305c229cc2638367007e1b3c287876913bd1b3e560852101e60ea21b6c76906aa1b3a122c22f04890d9e4c6847303e62b0a122c231048a0d9c1b682aa96cb257c5b1c2ab07460b6c4ae4b5981222d645394b61957a17cc4818b610ee21dbc40b4b618a1e2d824dec4730032006c4de4b618d9a149258bc09310f609224c6c865131907460a881d1162d263644e8844931709fc48448b38e160aaa03cc07916b11ede0f78072849317fc12445d582b22cf2170c50f1629020604c8080802b143c58a80148593294c0bb423f8baa08e411f8ad282ef227442f401595860b3c2878ac30592179404880170002005426384b30976140c2848b33158a17fc3db82e115ca2b1c53d81770de224cc1d7877b0746090c0a7820f16be0a0c40f86a5077a1dc416e88e3014222ca0bbcac712ce227404985e5012e24642328949127e05dc4c6885f149e262c23f8adb0c55262e5638a7b111d05de04985e50122025c23989c105561b3c3b4844d158205dc4c584aa8d9f024415585e50c020a0c55986cf13fd0b2656184c70966143c59982c9059e2b0a164c3a70de22b145398017002a17fc572889d08e60b24171800108ca1edc5638949127e259c53d888f15b61a943b4898d1582270429046cf8d9e2b025afc279041d1e163488784969b2d345644b25964a0d0a5aecb8f13d92d6e3698563942a27c22a3c2a1080206542a343a99586158c1d44b59958602542b18ab88f3334bc41c8d4b0f31214e432885295eb2b1c5108af49573025403c83a88beb176c55c40378a6e00da2c5c34d0b2633dc54b8d310b1617d417241df83be2afa558cec31561163e3ae85948b1b16342c74b558b5a1652594c34316520d220fac1f5157d216e564876910b52d4e3b4863294031d7c53949f9959222742a544fd9266227427e47eb959229ec4cc41c7829e27e40e342e5869a164c67b8a9706b213cc54d8d270b1a0b94500867e87b311cc3f54217957a0f642788ac10b76085a5a8c72b08e611aa5a6c4f10805220e171888306812d2e0b28ac09693252c10b4b4795921f643124b45889a18525a1c4c10d810f5628183d496832b0427482330449090e1a783550485085e3e98216967f0f6c4ba4b3d83121d3638081da84930bc415041f983f212d43a642438492090a59dc4ef07ba0caa59cc0a10f1d2cde56088c311312cd62dd8ac0811b148404682aa8433086410746a995921da43544b2f80a60d12596c1a708c908de11b881e849b252c2f985fc8493093412482aa923f2b04151878e82b7056c0ed48e791ce3b9a046c08d123d2cae0798520964f017c02e852692db0b8c42383468f1f2b042788165044111be697878f14b110b6239842c87ab11bc1ea48218ffe0cc20cdc50f017e066a258cabd023a25b20cdc19b053e2082187c4b1061d1f263e18b530f912c8e3ea85e50f8526266ad85bc84971e7c4c4824a95db250455589f2953b0fec4f548d595822a1c5764179958e2a1c4b28abd0ffe2adc46a8a030cb219840bc8a9c963f17643e34b1d85ba169258dc07b055525ae563896b0d26146a3cbcac90ed229f43cb4b139c5e1afa54ec68d138a14b2414c1dd03890bee17d8abe8b532afc13f888488972b0456386950f0e06d62d481b50cdd087e5608ac714fa1a5422588290f0e06d60da821e950b19b452fc59b0e7526a618289a88d673b0c4e98e690d8a016c35943618f320d843cd8a9686c3357c52f8360915f38341ab8a9c901b1ff43668b188c6f2524542880d0c6d087e28d821f0e9a0ab209cc139115d0d866af87990b362c4a197c361065d2c663ea83188f971f542f287ca8b1f19fc2c782e4865305a419443979cee0e5a583c0bf160d24e64638e1885130a2415f47858e5a1e1225acb4b0969145663f851518f906360c68938962f26cc1044ab1940e1afc558479390b20aaa1c2cac714f61e4a19fc33f07092bd6563869515e92c563af87d50d491f2e3a987fd0f952c4e0fa8a96953f09bc07e8a9e96232af4563868b12961294194874b0e1d2c363c6854496172cc42664b0784ea061454f4b05858a0d62581c5b10c992c0671789d295ff397c34d4afd813e192a57dc4df0126))) (q (ReplayFast.packedGroup 6 0x27045024b5795921dc44fc4a4993221292521c6cd124a0fec50a868b102e2afc4f58a491386118429986f115922b0c53d8a43113a14c43128559164317bc570cbaf109d2aa640b890313d614cc5644945942a2c4434886de8cab2af432a89450c1923763e88adb155104561fd85e7022a1ee43de875f0eb61d7456488dd15c20fe41fb80fd0dbd2b865638817175118fe31f8b570c852aa65638aa913e1270e48d8b85123123762f381150f721ef43ad875d0ebe2b241ff83fd01fa1b7e55e894b112e205c2b689c3123515961688b2088ff035c18f420190060ca208ac7d507f62b142f380990dbe2b1c08a894b170a2af405f80c9018e14cc5d5891111ba119c40b4115958a026436686df163204541fd82610bce066455e80c9018e14cc5db8ac7158a2c6410081670ffa201441d8a1508ce2be456088970b9a27ec3ac891d08fe02842b2892715c208a40e7883711a2296c5d14bb7958e201450a8af9094a27ec23f48dd958e16743ac8597032e237446d870f111d1b7e1fc83f701fa066455e462b8746202208ac6cd0bce18ac562809903322af406380c90e0a2b1c29980bf022a1f541fd826504b22c643fa880510762ea42338af9102e17344a089fb13ee167448e824f157e18bc49382d30dbe06f25dac5cd03d51b7e0a886de8c57066455e80bf158a026406380c90e0a2b1c29987d50bce2eac488862b0b3a119c40b419d8daa06725d9c6d7112d22e643788170cea22e2404c2d10ef51d0e540880914221d0a08ac461005621e41fd8ac503322af4063811515921c145d48ac68133026456441158592045404c4bb186ce39ca5d7c34f06aa24825d6ca150d152b665098ad897570fec5d440dd81ba00ac1504ba98d9a28544f54ba788460d0c0288a56974b24cc2f386ed170a246a5d1c7a90cb51bb643286ec951322840f5498791420ec451889188e83025c2d58ac0886b22943a042eb930e0bac21a87408c5322742fa45a3864e0f3c2d1424f9512093a2d1c323008e168c3144ba192c225324c1c98304112e7e564897b0d692e763ae881685ab21dc16a47e987de2e42186c30d0fd1264e239830313811b6e43c86da864b0b4419248ed957e00e44c981cd0c8d0f461e888ec91d71ff447546fd8dfa2afa5cdc02100460c0c1d182db091625723c4c807053e1e2200ac5bb150e00525cccabd0b76252c3ff85f30c1923263b488c8972f1d7c1f1409992de02625cac60300061de25c8c47317212e4e0e78a7f096d16ce0a8864283d32b0421f85b3150e1a540f48787055a1c3c41e89be97230c0c3f44b8b81260db204cca530c71021604280990c9503be239804301dd2e1e2b689c2844702842dd82229037206c1554aab92822aac4fa4b6b94f61ad45b5863296e723c457fcaff1cf105ce2dd817296b7024c104879509be1892585cac9161613424acc55912b12be636682e095db09bc13543e98ae628841f44acf854601740ed4a9f89e2162a544c0470c5d012e02582a0903309c440c425f84be2afa27bc7691465073e27b8a89158d06de0e781b70cd5264e55f803910b122ce275866d1581081e55e85db129610ba0bcc20702f11e2e09f89928bdf14c42f7478581820b9c66e4375959222741ba4313808e0c4a2f5c7d5116516365c585ea8b171e2c56445898b1a0b920e9c13f0f0907460e981d08527061454f426d84da0a4a01bc2dd006d05762c4858a81972b1c560815d10fe032c16b4a258faa28924b4ca7f16e5018e010806284f725a413d41f983222d6a0ecc1d903f120864108abc885b0c0c2164a4988e62bb2144c3d1051120363a9880c943f287c567492b8ffe2be2441c4731255132e1fc883e896f2b2425b84ca8c732b2431c8b870c2919be5248ac8832b0dcc0ca41c18d8e0702040c0bb010112d656084b50cdd1e8e0d3888284971e8c12542f1861a0bc23bcc7791ce12e3e03d809107511ad635a8ac89713007400c81f49707008c00f81f48dfb010c37e4b81900e1ffc1104b7f92de0f9a2c0cac914fa16025aac70f055a20f444745978b2e2d525bec21903612dee2ac83a696cf2d9c5614b7992ce1ad25a9cb5315910bce54382f294530adc301408d811a2b0a41aca29157d1e2e3c58835171a18ca3e9c7d305592d165a28ac896eb0d24577834a96e72b0453d878b158e05944cd4b7187fa0fc45648ac7089a27e2554caa90cc1023626f8ac301260e9c1d5885101e602325b7c1510cf2083a4c9cac70d221e144c9851a90273bb4792881291db11c4476497f811608220eecac512de158a0c0c22f03ba06023bcce73077e1de20b5c16f02d62b1c50a897e96db2af42a282ad0b6210ea2f7c26f138224822a9cabd0ada17bc2a948b3944a22ca5b4c0f707852d9e16783a696c31c0455f430b859e0c2a5aec47303e52c964ba820e921324245634b21869e0c9418e8879060a25044f7898c95731f145b487c093df2d744f746a99592266444e8b8d0d5114f63b4875f0a7a2b024dbc043157d256e24b805d164a256a17dcabf08e60bea4d5c9ab158120be564851d913a1aa45c6882e832b022428e40598542065402c81da931b2b1c382890985b60faa47bc3a3048620b60488a729057227c0f546cf9cd61b6402d86e10d3e0cbc35085911de23b7c0558585159639f22b1c55909be18e2298c26f0955144e0d3853115de) (q (ReplayFast.packedGroup 6 0x3be444e86ed03d60d5c6fc8e0d0d9a34f469382c5122a34bc6a287851a661e645608e830d561ab41fd887901ba27b40548abf19ba25045618e4b09560d640278e5f0d2e1de44da833500421102056c0ad01ee1bec43b8841034e27ac4e1894115862afc24c86f10aae12ac36e8175074503de12c8261158a04540578ac702fa038c55e80c9018e22740f586ed06461b34382851d15820fec2f380ad0ee21bec2268817034e000456189eb13da03f455f8499128202a425589c101ee206a172c6fb0de218e42ac89dd0f2a02a415080df16cd05d604e817481ef00844da40ad8d9a05f456280c9015e2b1c06387050a3a2b0444e811507f6098412c8639153e2b0c2ac855f175e02b456083fb01ae036c17240ad81fa02b407b80f908110c8e36687050a3a2b0444e83fb027e054c159876f168a03741508a9f1586156406b80db0abe2ebc172c95d081e111c1108323157e027407b80f9007e19d20bfc7a10d9d038e0be80af158e04541fd8ac504c2179c12c889d129605fc1b1851d1582038c77c83030892247437d8ac30de22a7c2708abf0abe2c82071c3631e4a397c741894b02fa22741fd8ac50bce038c366813907e205f42f382e510ea21dc1f987e1147d0fce0be8ac507f6038c36681390bce21d443b8a3f0fa2109c493862887e31dd417683f10f621f443eb8a4d15aa249c48e43f18d9a200c2f387cd0ede1dc440b82e486c7252c0be889d015e2b1c1fd8ac50bce0fbc36682ed123a1bec09c892710621f4417a431392ea0f0a17ac89d084e1dd448387d685db27ec3f08935149e18f2172c5e7120504e650789f713e1038e071817f02720d5c7068df9022a349c3c28d330bd224543cc8d2f129605f44138803015e3b5c56386ab0d5a3b0c56285e707de0fcc1f8851d0a6a03f469e8e4b18a6319c194874b1a8a20d44118334827305f42f3886f1205038e08a8d270d561e1469986ad0bd224543cc817f1bf21adc4a5817d100602bc56383fb0bce39cc1df8e4b06c60adc0718e711ce60bbc1df85e7022a252c1b182b703ea05fc6fc8d2719de1e1469985e9122a1e6440180af158e04e408a8d270f0a34cc2f489150f3205f40578ac707f6179c2dd85b711a62b0469e89b10b7a217417a83e882730fdc1f4885d0b7a2a6c279835919b9038e4e980e3098210540dc83f707de16dc46982ec81c7392c7388e7305de0efc0be80af1dae2b1c1fd8ec3158a179c15b87a10d9e394c0718103120621e4189854c81c739cc0be8803015e2b1c1fd85e718ce038c09c85b711a60bd2071ce711ce60bbc1df817d113a179c4a5817f03ea37e44138cef022a38340718a831c2a380466e82e518a6240c48e85f110ea188c51f44159c1a038c35e43f787f6179c189813887d338340718adc86c72b0c7388e7311f2200c3018b950a8a2afc2b4864d0a622cd2189c1b907e60fc407e42f583720fbc176c9990ede160a0dcc86f0e3105fe27e817d815e3b5c56381151a4e1aac3c28d330d5a3b0c56282690bce2b2479383f907de0fdc77c853501fa3a0c6298abd18ce17a4413880312962b0c72588350652214c3a584df1bf2208c48a8b0b1cbe1e6454d806b11422a2447f86b70b7a03740d98e0d004a21741ab8e190d7a38bc26089d31cd21b6402d856f0156161473d8e71077e180c1be82b7155905ee564876f0fd502be0bd84150836285436683fb158a09842f3817d015e05f4366817b0832104450a811507f6099412c83f907de0fdc4f580fd158621e440b8875157a137c348880313fe23d41768baf15821d9446a40af959227e428e876f044e088440b807113d61dbc44e86fb0b06069c4a580af157905f656286cd124a05ec50a811507f609641588af3113e2d5c38283ef005603244f88abd12822b8455f417b942a1b3408a83fb1d862b142f382590d1617a4492817b05622bcc5ab817d113e0ac436683fb04ca179c06280bf157a200c4a585b706ca245c29386f110f2017c29989f1128226dc37e847f072105f608b8461089214cc0648a05157d05ee50a86cd022a0fec56285e704b205ec3dc88030fd62af406480c7148614cc0a9869103a629244f8417b958a1b344928a15022a0fec13285e704b2251405f80c9018e05ec06380c9142a1b341fd85e71552040c07f80c7158a1b3450a83fb04ca0964159869107d20bd407e80dd0e4e12942b480db0e1e0d041a482b5088e0e8c487417b948604fc0a982b30d220bd407e80dd0e4e129406b8b7102fe1c3c4f88ad9062a0ad44a089910af22afc48781d306c60e8c3d8831314721dea08bcd270d5633bc3c28d330d5a1b344928df9122a1e6435b882b06ae383435e8b57113e2bcc7418a1513d627c443c8941157e33741ac8ae118d21a5c54d85bd10ba386471786bf15861b3450a89f119ba2afc4a089eb10f23be46298b5715e613ac44f89251bf21a2c76a851919de349c4e084df156614c45d7800505a20c8c427857d008e0f3c0d981170b2e1ec40dc4117855a1b9c08b82e51a7a38042e088af0c4e2edc4a4893f0d9a28544f88af3124a05ec3b881770fea2e8a0bdc6cd142a27c44a089eb10f205f40bd85a3012e1f4456d88dd041a20dc46c88cb046a196a5dbca071caa3c9c3674ba3949a20da32dca4d0cb52b862fa8ac30de2270426f8ab30a622b82502cabd1006252c1948ac30e96) (ReplayFast.packedGroup 6 0x1fac5cf88170f7a15642598587175611842578a15074603a44fa4067834e1bea032c701157d01661fd844913ad00ae1d18497165e206a013c02515922af427e8ac50a3a2b044a5889d009e045413085e704b217c431489030df62b0c03383cf10f227e4496897f10ae083c1048ac7045e025c24b8165175e10d444b82b3157e1dec06b82d10e020162012c5e7004e1b5c06a804f004a009c243849b02ea2b0c0fd80f707461ecc22a849905ca045426f8065157e02b41fd826904ca179c12c80db079e12fc3bd887901ba0ce419b89f3015229b41078209037a1c0429780970c5e078c099802a81b7013c01280270dae1b542e681eb090e126c0ba8ac303f603dc1d187bd05ca045426f8abf0bce09642e189c3123a0b7443c85130ef6036c1e583c501fa02a41048b250e81035606a8abc80570ecc1f64027958a009c56385191daa009422a8ef909320b9408a8ac309be01940fd8e4b1a4e02b4629834d0b26030469989150f3234bc66e8abf02ea03dc6fc8e830d561ab402783fb1d8609a413285e7088e27ac4f885a50e1621e443a88771c1a1de4155835707462bbc002884f13521bc4015817910f2040c1b2889f117105e66348179005603dc1fd802508aa12644f588791586111c0ba81fb158a16941d181f3008e099408a804f0e160aac42786f115de009c56384df015a179c12c81a7127e2524289867505c603f446e80a9130505e60d988a1113a17342688f2715ce073c2be8e5f04be19dc19a88c312d626444a7402b81ee2b0c1fd8025088e115424c89eb10f205d40fd8ac50746099408a804f0e160aac42783c507961bc4243849b004e137c2f38259157a019c1b28b25113e05e45604027804a125c02740259586137c03281fb02ea013c1fd85e704b2009438283ef055e00ac0648027157a035403380df0e120aac4a08577065500961fd8ac50bce2b1c012889f11360b7406880251136227c16e82e51586137c03281fb157e05d407b83fb0bce03242998ad907460c943bd895d0de2036c4e18a3101f90cae1d182db068d034655e80d1158d0b9656181fb157e013c06b82d10e02299453680671411009656184df00ca07ec55f817501ee013c56282650bce0e8c01285e710f2245c19285c4804b2044195891705a2009415582e515f10cae40881fc864b21e41fd80c90a662ea20fec1b30ef5019608a825900ca031c1048067157907ee08a84df04b2024442b807b0152019c1d48abd01920ec2012c11509be21e40ba80f704b211241fe83ff01fa2af4033885704120e8c03281f3004a14ca0bac04f01f7008c00f8abf029e1c0453240f790ca2e92074c9410a7d037e53281e1157d0316277832a814b2af4401868b0e2e14b2034c14f099d019e054804f022a09942f38259129607f403380c9018e03ec074810301fa037400080df01b601a456183fb09be1c142998ac7017202944158322814b0c945ba40699592227437d81eb13f2256c5634067809e0fec130806715922274034855901ed01a656185e71296019c564889d03662b1428e8ac1009e04541fd826104b218a42f889030df6035443a89f90c6618e456381cf0fb225a424b816503f605d411080a9018a037c1ba80a500d1031649d83a716ce03cc062432593fe0e8a191c2dd15b102e6561807b012201e405c41fd9296179c42940f783fa2d1a052c0a506f503165b0805880d712644f540679586045426f894b0bce096403381b311422e3c5628ac30bce252c03381b31142137c13486f10c522c2c26881cf113e270c40b887902a20fec0b58ac309be228413484d1039e2c2c2f382011296013c1fd8ac50bce01ac563870f055a2b1c15b868715ce0e8c32e86450932235c3dc8b2712d901ae32785b1040d019e561811509be054402783fb158a09a413285e704b20314158806b00ca1c1c1b6820d07520b4c16880790556000c172864301ee1b54001806b12960fec56282690bce0d8c001806b1296013c562826904c2179c033889d0649019e001894b07f6179c48b806710f2073c59883a300a62b1c1918ac711ca237c27c896d09322b9a033c06700d6252c2f384d10df619140b3899b170216ec21e88c886c718a458584d1158e073c4e3870f09f21d2c2d887b911c226bc32240f79296225c40b85f1064a270a062cac3022a137c4a580a9009e2b1413282610bce096406e80c5055e009406a83631182228425e887506ca05d407b436381aa2b0c26f894b171e03da062c0a91586137c1fd8ac50bce0ec415085330e0a000406b8b67158e0ebc04b83630e86252c44f85b70bda0d943dc87bd126a249c306865307ca23f4062836686c70b74068432596162b1c3a187370e1e1fdc3a543238b621c3a172c9410e1505f61a7832482eb252c00c802100da01ec03b80910862148c3ff88c3087a0c6207bc3fb0e6211244a089f115f21c7c563855510422ce206ac94b0f761ef436a88970b9a16dc2f683d306c903464018944818b20dc2ee40ad822a2b142f38259018a02fc06180d501a22af40568ac309be0e5405482a111fe2d9a071c941136e0c7a057cac30126137c5b340ad92960fec564889d05ca0d92027c0af158e038c55e80c9018e192412c8ac5022a02bc563817d01c62af406480c7113a07ac37686cd0e0a14745608f25017e31a476b8cef07f63b0c13285e7015a))))) (q (q (q (ReplayFast.packedGroup 6 0x111c1934179957a036e1328025157e037c56085e710621f843e88ac504d21b345618b9101b505c62138a4d0fad04ce4668ac081d3069c56083410dba2da206fcac30266037c1348025172605c44cc80c7019205e40748ac504ca179c12c84a105421ff41598b93101a28cc36687d10fc2221c55f8563036208245c8820f02ce025c09c84b50b561e9440b83e1116e19c444e874882e309a40128b9300c6179c0d5889d11421d22099c133158a25bc0de413382f203a406f8025158a09a413285e704b22af4064896f12e22b2425b84a101fa1ff409981710e922a2455f88a1109a137c27684e70362052c0b38169041212d40d383db07060e241238917097e12e20decac904d2009406f80e9172622640b3806304ca179c55f8749036222841b880fd035505e65628ac712ca2b1c50a8269004a2e4c0bc8ac70d2a146a0bccac5158e03a413480251726037c2f387fd087e243450a8a3311b6235c21c87d10e6e2472074c0df158a09942f3825901d205e4563889d05921bb40de893f1292072456d84f6839305e45638a15158a00940748179158e09a45c989670d2a146a0dec89d158e0e3c2ac851d12ce245c0d988790b0e2afc4ff83a30ef60b4455987fd0ed229f42b189bd0d9a28543e0888313d621e42f7417981d209a40128b9301be018c56285e7113a14744ac87af12c206ac132817901f906ae55e87ff0b762d220bcca8d157d03a6134802500e203a45c98ac5158e20f44e28965111d03a6134802500e22b1c34a8269004a01c45628ac7096e08745c980df00c6179c12c8a150cc6210c07480c90ffa05c2074cabd0ffe16ec074879082eb03143a341718266038c55f413391260b7458c40e99732252c0e587d281bf2b0c3a9876915920094562826904ca179c12c84b709be1d241b888a101be03a448b81a712962af407e8133109a05a40d88abe82671d9c3a987690e922b244508765116203a44e186f109be1ef45638a15152a2aac1818a91157e06c40a5885710c103a63b28767102d037e4a388fb116d037656087ff0b76075a031c06301ba1ff456040dd80c62b0413480250bce037455e825904ca2b14064868515862e4c15b80e90ed21d4c3b38ac9096e205c26f87470e92037c54488b7034e04cc0b381b1157d04ce33588db026605a40d88abe81d3179c562806301ba2af412c8269004a2b0434280e917261aa425080fd01be1a2425a40e9958207645638a870d1a25940eb80e90cb905a6053841d10ae08241c4837f0746102c5d34133958e271c4b2865c81bf05c40b487730f3e037c55f40e98b72236c46b8817122d03761348ac5004a018c06e8ac10b761ffc2f38ac31726075c3b487670e92205c46040e395921d1c06fc4df0296083a06ec685158103564ea80e280c7018c0128ac504d20354031802504d2179c03340d5958e271c4b2884714260e1433081cf096e2b0a033c86f03d60bf445083e280c72afc06a806700c600943ea818b01ba03dc3f087d10f621ecc15b8ac504d2179c12c8ac3060200442508459059e1d1c453883312de24b45378139175e0f840fe40dd8fc21f443d887b3004a2b1413480fd157a2b0c06dc071129625bc44e84650272249c17a4071959213c425b406380ce03540128ac504ca096403181510cfa20fc0e280dd00e2035416f80670602018c0a88ac50cfa099412c81c501ba0adc06d849701be07241a3834f136a2b0a06dc06701aa2b14031867d04ca00940a8883f0ce6079c0ea82b704b203a406d834f06aa26d456140e98d9a09842f38a3310622af4074834f06aa285c1d140e985be0c04562826904c2179c12c895d093212542428a950e4a21dc02f85cd0812069c07c83db123a0f0c4ba8ac3079e01aa06ec265004a20fc5628259039e13c4564896f113a266433780dd0ab215d2035c4e5097d018e06a806b02c62c3c038830104b2179c1308269158a009403380d501ee01ac587816300e203a415b83a306aa0d3c56184b7094225bc44e84f70c0e248457b852300c624b403788c50df503a636680db06321fd456184b709420b3c4b7889d05da18e43bd8139149a0f840d940db81aa019c012826901ba12dc56140718d9a009413485e701fa2af45618831100612dc3b787710dbd01ae06a802504d204cc1308265158a009403380d5151a03dc15b825900d615645298ac3175e03740388301113a2a7c16f84a1059e14744fc877b044e153c21483cb078a03a2038c5e701fa20c455e406b913a2b144b7802504c2179c51388951336089c110840100e2036c3de86fb0ede1dc436e881700d5036e15b83a308022b144b7816d02d218e442f82d70fca1904333894105a629544d482ab01b60a82099cac909e212dc5614115918628ca074c2330ba5037644e8ac512de179c3de86fb0ede1dc44a58817157a27ac06380fd0932100416f895c81b7258457240d7952217ba06acac5158e259405440c582be1c6a033c025158a09a41328067060611ac2398abe8003000453d844d17422b0c2b18921015b0b3457240a9975a2b1a033c499091606ac563406582962df2027c48f0189009e73883b51ce50096027811507f62b14132826104b2009456480270a3a227456081eb01522b0456485e702ca125c56780650826162c033895a80cb2b040b28733044203e44ad82db00c902a65638b5702f6) (q (ReplayFast.packedGroup 6 0x258c56183cd01190fc64f78ac6811b2b0c0468093023e0fb601d80e087cf04744c243e58da221dc3ee43e3851a0382034c3cd012601a416882cf051a14ea1e9c915069a314c31185f5113622843148ac907a6187c23d82b315860d3462983cd058a319c14187d515f6024c26f80af00f221441d3828d05a214ea1e9c89f029a050c162834d18d2314c31187da84f7218c13d438591422b0c26f838389a22ccc2014323828204f4191437f89021224569437b8eca1912032cabf029e019410743758ab2137c3cb436780320084490436387462ca21acc8350cf50cee5638a150d2a2be44a98943175220ec2c688750fa2045219cc1cf09a10cde4c986cd04b202944e043358fa21f8456a43318d9a28544fa4325958e12a4253431790f22504228855a86031b3449242fd908619a217aca290ef10afe5d88e7084ef09dc2828479057d05861fc816085cb1ae435d86a71c310b5e3478b3685230d341ac42698b76255432642658bca1f1a130c5e51341096650a86cd14a1091e36685248467265452c422f8c7e2b1210ec2c50bb631a20e9c87503a6205a10cc81709ea2ea2106c093041a2bec433421383e6213c01f8ab283fb0a4414e8ad283ef07dc55f41fb902e0acc25082a082e7050455e880b08f6252c0b941e7926a270a0edca1b0b4907666a48d5e83af04bc53141d58c1619320e4c9c3123a227c40b41c390ca270a0dec86507cd05fe44d82c682ef3b0c56289d31ca61acc0bf8b94804b27f40124175957a202c19841459296202c2dd85450ad2193208bcac712ca285428d40f782a224145b740e98a6610b2072cd2709d61702061c0c30a6a0c1c06fc2cf0e69036e38789be81af15644ee83a681ab28543c040c9975206642338b9c818b219418b40b7957a0cec21d80a1170102d6493891c814b21e41818a9480c707245614025936e250406a400184d2009400080df1582018c0388ac280cf014c0f081da80cb02d405b81c280c7018c55e80df1582000401282690bce06f406d4063958a037c560806500020594012826904ca09842f38067113a125c02e8acf01d22a7c110887f013a03e405b83a306860b6c3808abe80031b3406b85e704d2009403180df00ca2b0c07b81c9158a2b1c4b28ac104b20b8441d8ba9128221e443a8abf1382029453d844d0292152c50284ab018a0002052cac7142a2b0c562896500ca009413485e7096e073c0b580a5157e09a401280df00ca2b0c56080c902e9029655e80a510062c4206bc269004a01942168abe81a32dac564406581be2b040128ac504d201944b2896f158e01c4561406581ca1b340318025158a09a42f380d115862afc12c85e704ca09a45628ec3004a018c06f8ac10bd2039405f80c900ca051406b81c9123a069c1b28c69158e27e472f84e10d9a24944e1886f06ae37e43c289151a6a20e469e89b10b7a21747068e191c5e002c35686b70d7a21dc43c85c31a4e13ac6298a1509562e545d781d5003a0014168857d0ef620d41e283cb0cf619fc70088af03ae045c39e846b091e2c944ba814b0002038a08bce83158e28543668ec3158a3be44f881171562205c0e98f27132e05da0eac4ab175e2acc2f7805103a9034655e80d11006252c0a1813d029a227c2db83290e962b0c3ed843d055a28fc0b581cf096d000600080fc83af250423989f083ab111c1a240d78d9a2b1c4928a150de2249c56181c909c2161c06b88791222075450f8adb157e12940e58691022e205a0eac6cd158e285449286f11586072427080d710f2161c18c87f5100a1cdc2528691102e045c55f81cb8956065e23989bd15220aaa06bc9eb15562afc18180d6828b2b1c50a86cd0faa0b242338b190fea20140e58ac7142a21dc40b85cd0b3a165c3ac80a1032e1cdc56184a50e8e059c42581ff0289072e4e18737157e2b0c25287230e8d065e563891d032e1c3c56640658192037c0728ac1004a09a413285e704b2072c5c28ac3158a1b345638925142a01943b787710ebe205c4e189eb15562afc3788303137a2a4455981d70bdd019656286cd158e249450a8ac90e8e1d2425b84df056601943ae8817130e27ac55586f1157e0c0c4de8a910362052c29081d510c1075e2ac86b483ab0244109406580ca2afa0e5c0c901be2b04012826904ca179c12c8ac303921bec48b8ac90e8e12dc43a887709be268c55f81b1029608620e4c89d11421d220bcce711ce60ed44f1836681cb1b3406f8ac1004a09a42f380e502f2019c0e485e704d2009406f8ac100ce126407441c983921dbc3b880e9102e122c4f541c981be2b04012826900e22b0a0bcc0e501be2b0401282690bce06f455e40e982f2031c06f8ac1004a09941308abf151a03f420082df01d105e606f8ac1004a09a42f38178837b252c0bccac300e2227437d40e582f2037c560802504d209942f380f700ce039441f888681cb37e406380c90d9a037c5608025158a09a42f382590542100416f81bd0192031c15082df08020d5c7068e83017e314c3c2800b0bd2245469a86ad01be20e469e8ac100c600947618ac504c209640d3894b170a31a454f8ac31c96128472f8f250fd6026431c8ed70196349c2ac8b95175e03a40998d2f0812122c6a2805101ca3be42208c7d106a0cd20decac300e21284167889d0fd6026431c858b0366032c2ac8baf12ba) (ReplayFast.packedGroup 6 0x1e1469943f18f0a34d2005c785001503060608d3287cb030469a43d18182002a12fc25f0ced0e2e12f867a870b097c698434d869a0e2a1c1c34d0b250b16162838a8193259406442218eb608821b3c385159105760ae858886c31b3421840f78cf203da17bcb7915910b7e00f8366850b0a141e8427788a22b22102c3831591080e1e5827683ff252c2e6892281e3021c2f28df9126621944e140e795320bda043c08719ba0b9c06080e719ba0b9c060808701e2114c35b8d67101a349c6998799122a0b146348c6707a617640ff848115921da441841ff8d9a0b7a073cac108d6114c35b83e51072359c66e82e7018234d448a82c518d2039c66e82e7018234d448a82c518d2200c1e98c67157e09d4021819108e615242d48205135a21640ff8203159228041b040e794361b340cc875d0eb614dc07343e59a4e34cc046436188e60b1463485d918ce02fc13a804308661f3456186cb0d8e0f3420683e70db6073216fc1db1589087636681da81e3337417380c10016116435689151a66349c1628c690ea60662066c2c50b25021e0438d6708a60334005845908d61ab46998d2701e21ffc58f40f198d20b1448a40cd81820b9c66e408d958234f427581d8810f337417380c1090a337417380c107ca337417380c1001610ec4068d271a661ab435b8799122a0b1463483d309120b14634821d0182349c69982710902021c6a48d3b157e023441886cd0eca1d9c40b847f111a0a840a580cd09960fc2043c0c11a4e34cc2408d5f0b3623bc1d182c518d208741388001157e010c41886cd06c21d943b38cf7102e33bc02e8ac5152a126450a8ac702c20b7c1628c69043a2304043854101e2270c37880e085bf100416f812689132b2428e8ac487cb2b0469e846b09d61adc6af8d491a6634d46938915058a08741f28c68890b319c162891508b234d435b87991072203469343e583321d743ad88171296270c44b83478c420f9216fc2df068d12060cd8cef19ee2afc1b089ad1a7635221aec5bb150e0d7223fcae91142252c48b446b9a7a2b0400584eb0d5d11660058d350d5911464bd885a889f1d943b38218888f0f24070443b8876111c21d85930182002c1828abf1ace1f9c0c7805f157a17cc48a8d350d5a1adc0bb8838888f114c2c980c100161ab469a891488770c1455f82c518ce31a43f78d6708a61b3455287851a4e002c69986ac8873205c4fa4435926617944e144318ffa29da214c7330055106e2fb88a3102e220220cc09309be21ea1f6c98b04fe053c15583c907d9044e3f9812f0b7e15f2024cabd05560f24024811288272af405f829b0961103e56483b10e91102e55e80bf11110fde55f82d108e61e4a1f9c40b15910fae725869d15fd00be3df802e87d3113c56343c189be0e0c00783ef09a90d0e5418a1d0d4e1a0a189c09310a10c3e2338218815f02bc561423589b62d9a110c6c70ff5084e56382df07d505360a6813d02861b3445188ea83a72afc137854882ef2af44a58174824f0a8401c8546816b24fc05a4125876e0ecc0f1410b954e2af2083c09309c501fe063807e81eb073c53d84b680b31e7c11a8ac0806f2b0402c8a1b006e1fe4415889b163a2b12073ca95158900de5648b4f12a21fe4415861d070a226c01b83c1061d01a601f87b680b32b043ea8ac9169e0a0c189894b1586137c2558367175e01a42788ac50826039c450889b113e2d3416e83f901ea0fec560847908ee0164223887912ba0b6c20b854d10fe049c59f40f581ea1004052809f00fe1264080810301fe0d0c20b822081eb2b0427884df09562ebc1b3821313820f140928b65092a103c2428a2c81cf2b0426f84ab175e0d9c48b81b310f21dec10982d108f22bac2a68ab30216049c08380f5021a0f6c5a087b680d30f4c0348c53069a164c0608d35107234f456087d5136216f400586ad06f210241418b4f1d060c4c72584c115922b0c26f84ab06ce397c0738ac10faa34f41e989b1169e0a0c52c8d670f661ec42878413158a2b1c50a82e112ca029454a894110762b8444f85cd03a61a4452440e7918e0fa45608ac9158612ac7938177060611cc56184df09562ebc1b3894b0826116c4c981cb03e6257455983cf036600e416c80e7039222841d482b301160a820bbced51c963be420987ad02ed0c4e3ea8b4f05060fcc5648ac109e2257c4a58ac309be2ebc038847507f60fbc1fc88a1116e23fc12681b310f20fdc25f8213020e0f7408683db08ee0c4a1f9cac115921f541418ac30956137c5d7894b158e1f445a784130e860fcc45088b7123a06cc43c82130ef625041698389158a08244b287370b650fce1e9806918a60d342c980c11a6a20e469e8ac10faa26c42de800b0d5a0de42048e4b09822b241418ac309be12ac1b38b4f082637e442e83e913a6397c73486d912960fcc77c8ac70e863b5474187e10fa23c9c2ae8ac51d8605dc02d87ad0ba229642c28d671cf61ecc09c82be8827252c429440b87de01c2204ce0d06ae1af20aac2e302a90fde02b81b908110fce18184731592137c2558367175e072c0f981b3007222842eb83f300fe115408180ff068906ee56084f10a7101a656087d5159218143118283129607244e18ac310a60acc43c84df0956262c1b38068834b06940dd43f39592133426f8ac2815f0f34057408d817e))) (q (ReplayFast.packedGroup 6 0x2653c800881a32b2444e897b01a115ae244856a8b9311d419745b788ee191a2bac8711df215d21cbc397095b21c477885910d8623cc02d8ec907023b6c256454f901e254c2a745959df2164200ac89b002913d6761879c867f397c2cf87830b0a0e74729833e876f0e8c27e80b0867f3b0c19f42ff87660bfa19fce5f1dae3994279858510e21b94221833e87670ecc1db8ad288873b5c5638ef11de63b9c77487a11db6110c27a403180622b120adc70102b60aaa2b5c56b065d0bce42382f28b070e14197433f88360cfa2bac41b1de20cfe19f85910709149e76485268ad7164423a45658dd23bba1c0c3810dc515561c08ee0815702ac371452781563b82279ce6b1cf912c673486c487a30f44356400b80161ab2246c6ab0d591226792869e88f33c9435144759e4a1a8220dcf270d3d0eee79386a2870b3c9c3504251922e094448c4367834e201c2e44097812e16520a1c14309110c3e2ed85d285fb0bf415340b98bc6149a036c06d00ee02e2170c80112250b762c18ac28443200c11040c7818e2bf2144c89d06cd05ce09e813f02e509ae281828884bf097c10cc34d0709084e50a86cd13e1077e167802482bf1304361408f873e2d32018c5c1011e16b44068abf02be17cc2fc85f7157a00c418780e882bf023c406815f158503a602e8ac105462b1c074819d9582059450640e9931a03a20afcabf0d9a16b40ce894b0cb6200c0648ac105320614563816509e2125c3c7860315a202842aa8b270e3e187c052815e833b0f3455f80430d9a2b042d68abd0546017401881950aca03a44b282e108ce15d412c883b004a0864167875d15be2b8c3ea87310ba212c20afc02309e503a65608ac701d2059427884970306187a074cac70e0a084c15040df8ba20382047c5ad01be023c563848d07de2afc0c4805d02be2afc06f805d0606023c56384730086123407489e913ce1b5436b85cd0bca1d5c338889105ba1e8c45d415f9582059427882a31212187a074c08f158e2afc317850f0ea62c8a06fc5ad157a023c5638abf0c5e173c2878586811f259455f815f05922b2406f8abf0c5e140c28480e9011e2b0a0afcac1033a2b0c18188730faa0b4c31f85f90b9a106a074c2c91592037c55e8abf0c5e173c287858681bf0b245648abf01be2b040ef85b70a1e2c1a06fc1df05922b2455f80e90a12140c561808f8546017402a8043060612441e6887302fa2d7406f82cf06a60d440af865d167a078c04783bb047d03a655f81df05922b2407481951585077e55e856b05922b240ef850f0ccd077e3ea8abd0b9e2b0c1648ac9157e11e40c48473008609ac0ef830316ba13f455e85f312961f243ad875d102e22dc23a456b8ad62b02333c65b1579173e2f9894b0daa27a436b85cd122d026e04d89aa8b6f2b1c54387530faa179459185cf11261a644f082dd108616da301cac1158e059414c8497030a01740c783d7131a187a2b5c94b0bca1ffc49588930c062eca134c56b0ca209a2332c38b134d0a2623882888cbb12440c4860702be2b3a06fc195079a0c1c06f82a0846f08dc1d1465b8d9a161a329cc7f0cca31f2325c8e70a7e2b52324c6cd14362a52321c75b0daa2c8a320c3a300a60aaa31fc6cd15ad01666a980591aa116b6564875f013116662d685990b1d11e623c82888063061c01840e980aa03a2317c3ef085918ae3d386b08c430fec4b784b6813f027c382461f95a21d32135c29904ea0004135460d8686394a1cdc09f0736192a303c1950491165e69e859715811816000826a85931d7c16445d58baa0aaa301c75b0daa2c62145c28b146d17a67258b008bbb2a0c23f45d3926621940ff45d18bce00043e145c190ca10d22dfc1eb1056226c58e459f9272167a2dece71077a39ca228ce0108a116de38a86588b2f29ac2cb448194d62aba1dcc3b903e9114622884808437284c45642158002359a088c21b042a04420f0c499091607822d9ccdd0699148e253852284832b0469e84eb048113d627a8ec88b53230c560459f86ae2c02237c4eb08dd165e6a2859389d626722c5cd2709f10fae1f588f08b1313b42738ad28b0f17cc522458381261dda112c8070ffa0892024cabd017a01222bcc6d513d915de43c81a7122d078636689ea80a7078402980728aeb2854052443b9c0210ea271c05f09c515be2ed844485e72554179455f9c06167a2aece531c95155e55e894b0be61ffc494454f9422244a2a6c38b14d21fcc39d4083818e020a2a4cac1148226aa2a3cabf031211cc385453f9dce27447744539869a337229bc2311059129e67784a689032c0424086a71c2914b62f989028a4f21dc4854525832209bc135452399ba0e1228ec80705361f121a6c34d152e260449e82908a37073c278866089fb13a4277881e89f32abc4ce843109ef13ac25e44f591e22e5473b44f3879a18aa059c2fb01662212271c05d0e41136e280843489a3000413544cf876212fe27883c0897b34ec53444b9891a2cf2259cac11a7a13ac6a28988895f1b343e042c5858a2a5c4c0893d1609129e0668cf7130233745824495870a3372073c3d107ca1ab441c80e68913054c3c5448595861f1455c8283171d120671889d288ff38c4503446b9c621afa22cce2f140d11464638e1a85cb2174172443b90ba386a219cd5d0b7910c66ae8a58881b) (q (ReplayFast.packedGroup 6 0xa4470683570706349c060834d0f3214442e08df90d6e1af426085e51a5e2afc7418ac51a76351433489a516021a1c3c18585073a1a447328e530f5a05744d3894b0b7629a444b873b02de1aa221ac4df169a01fc3824179957e009c2de877902f207bc01f85b6876b0dec0fd808b03a104ae095847715a50dee4b9868f06f50b560f581d71586137c56389df0ffa1b343b384350bca2afc2a182d5173611a44c989ff090a0aaa16ac1eb06ae277c3b28e4b0ece10d46fc8e0d1ace314c1c18d27018233741a687991532144422986bd09821b342f288bf102e270c3078c7f1a5e18743e881e7157e3a0c5628ef9152a286450782bf076a314c1c18d27018233741a68799153238341ab85111bf2114c35e84c1157e3a0c5628ed70e3e397c16a8897129631a41bb867f0acd0ed667782910a9a17943fe8d671a4e314c1da858b09f21df4681894b0e0619322a6cdf91dae1eb42a64485802612122b3c7ad0ad5083e12188f7029e083a0f5c1d715862b145638a1b151205fc2b886cd158212fc2d2417f8a1e20ac0f5817f03b515461b9807e8a9b397c2b5451f8bc61b4423245158a1e0992232c5510ace0b521dacd6718a615321c5c3ef07b10dbe22886c306ae0cfa1afcd011a0607c41b741d783ae2af43518ac5105e2b242f28445113a252c2328927126a2b0c0d98ac110060d7c2f281d7157a2b244a5889d0df50d7e2a48a7914de2afc397896f0d9a24b425985370d5e04e20ebcabf0d9a2b14564896f113a179405a82ed0d5a0ed42a48a79096604e45618ac7105e2b0454f85c103d6075c181848b13261a7a0ebc6cd159222740f58e0d06ae1a8c62983831a4e0304562882f011a14442e08df90d6e1af41da8e4b0982152453c8ac7158225bc35682ed0bca02d42758d3d1d063b5c6b38601126e169c54c87d1066a201c66e8c69134a192c41b813900b22c0428f8b9b0f5a1a1c72984f31d8616141af887103ae3b6c764868d0c4e26e4329838b02ca1aaa259c6cd066a28f21dacabf1592392c44e81eb06ae38342e08df90d462b144178c530706349c060808d0bca1bec4a58c6912de1ab417689490ede1dc436686a70a2a14e469784b3134a2c0469e8d451582197456385f7102e270c1e785110d6e1af42608ac309d63a0c76b826f0d5e3be466e8ec30716269c3d68e531cbe0ed2357c30303951ab65648a4d14de1892355c05d0fe62cf2214c95f08511aa66778c5319ba194c1488c6914d2200c2b68b0d0c991a9e4fb8a0f08711a1604586848d4716b456246a1924e192a2fbc0190bed0bfe16882fe82eb15b40ba469f82662d921ecc30307b10cfe7008e1515060cfc56246198eaa1b9430c86328d3325bc0de444b95821ff456389650d9a112a319c41b0b22160a30cc4f51de515ae22886871ca61a622a4cac90ad618ca0c0c0670a9105660ac81808ad72e3430c43b59cca1a1c279805b0b0a21c437283b50ad5178636485e08cbf392c346439b96160e6c34b444b958e2854225452398a614e42918a6b18fe31f43f9865f0e75135e26b84e9040909963fe8264836b340c3cd86f503690366499886501b2270a34cc7831cca16141ce86908d2f1c14038469191e61d54372841b065e0e142c88ec30769084e4b282128bbf1b5c43489ec81b3177c06c468d8d3a2dca279cacb09e51a1e72f84b08303053c0c0468594e60eac59583a68d07359c10a87288c1309bc00086088b5f16bc1f4467f99ba086469386468cfb2af44a5874a8cf71dbc36a87c2896b007c011815a854f2b0415388c30d1e12d204dcac101360aaa025c40100950cae19582aa8cf306cc5484677806e18ba21bc8a5086d19ce1168b5e8c5f1b3421040599a4e31a41628d2f1a8a2af46298059133a10c40028a23025e0e2a02cc2c51a5e314c6a2899d08620164317466f95a6121c408424790da091a2e9ca910bdd087e560876915821ff410f451181820f4221ac7fd086a136c28885d28cdb0d5c58046659086223a2d8c5b1085d197649f89490bca0f8419a87f50f890c6e163831a89ef314c27b465399de314c55f8cdd0522185a2fbcac10536007c0108133161e15220bdc97b16ae2ea40bd88168aab1f8c5d4454d9a4e14e46978cef157e337414885f682bb349c6348abf1a7633bc6298cdd0522185c55e85391a5e351456089a702ba19b4329855482bb349c66e8abf19de314c148854d0a7234bc6a289a70b36057230bccdd0a9916ae000826f154513de55e8c67104e0d62219c98909ee10ca27ccc6909f2191c63f8c7d0fe6197c39d4571928e17943fe85ab128e179447d87670eca246c338889b0b9a1cb42b8861d117d16ae37788ab0c021b1c2e68917123a21ac30b85aa8ba71b1c455454d98a6197453441d79de2174a0aecd2718a614e46978d4502ba05b40b788b303ad057669385391a5e351467782910e7615340ae41d78afa19920aec15d03ae269a334c989086619b439d8a688ccf2b042758d3d1a4e314c12089b90cbb1e341c5854d02de15f22aacd2719de269c52f815c88873b2c2aa43bd825e194c17a43b59de21464221437f9ce239cc1da83bd06fd16262c483c08c8f180c66e825e8c7f02ac37285191dad18be2be838a8c07164c2fb45f9913a07aa2fbcd3b1a8a2b044ce8a8509f1095e021825687e30fc441c45d38156204a2e8c3170639) (ReplayFast.packedGroup 6 0x2af44138c670a720f940c58cdc862f114472542e180b61614170407f80ea1b3455e85d902e62e643f1807e861f177c4328579061d090e3aa86e503c20cbc1c284f5048502166938085157d0b8643880ab05ab089410c85828583143c2b8406b87960a04035428f9de611e2131cef30775090e779859484673bcc2d042259de20eea10ccef10b2907fe7658eda83d73b2437541e19df2106a0eccef90911075658984b0836311ac258419d898212c20c5c21908ad06061a1847e82f70d0c72a4171850609c43e14085810a191a0b4c6851585052600d84b481fb143c1c540e982f62b22004c9570011031e50882e0810b14e424a407f8bb622fc1ef860f0eca07fa03ac1d7158601d40428ac1158e1284278807f07820dcc0bc8abe80eb2b1403a8abe80fb25bc2f282ed089a02d407384b280eb2b1c0428ac11586075c03f8075094201f204fc96f0bca0bb4366875f029202d409c80e714f212ca03ec5510b5501d655f835703ae01f40428ac312de06e47068d670d3237e46298383162a349c28884530d7a030469e8ac109d6076454c89a516262b1c27884df0d9a04e417685e5113a3be476b85371d0602d4725809f00ea1bec182894b129219740748c69051e14fc15f8b010ca63b0c66e89b900b22054313855d0d3a13cc1cb4085958e075c04280c700fe0e2c55f408580fa2b1444e80b112de1da40738084818f0d8403e408592de22742f282ed0d9a02d409c84b280ff075c0428ac3158e128403e84c5098e031c560807f01c62afa073ca4d14de292a071c18f03160a82065c26f13fe2144045888c818f01f40eb800f158a25bc2f282ed0ed21b3409c889d109202d452684b30163286431b408580fa2c5455f8ac7158601f40eb800f010a22742f28ac512de1b3409c80b5013e1bec4a482ed0cba0a3c15f853f129631a41ab84bb06c2392c7068d6718a60e0c69380c1011a2a642e08df9134a2c042888379081213047418ac109d613140658d3d09423be476b80b115822b1c24b819d083e05944848adf030102c629c8d2f1a8a26743d68e5309e6161432989b90c4e1a7476184ac813f1794176889d126e180440287f502e20cd203ac76f0ee21bec40b81a703c201d2042c5f900fb2b1455f8ac3158e075c25080b100fa038c560807107f203f427886210536063c04f83b10d2e0e6c2e08b0b010a0f5c06383a3080a105c1cc839f0ef6295c18b857e81c72afc40680b101ce063c56381d71586080c03e84a109be09bc585837311420ec444687050362213425b80e30bca13b40b48423083a090c2bb895c824324d44fd863c81cf01f456181d7158e137c5448b0a816301f45618ac718a60e0c6b380b1024238341ab86cd1d061794505880d15722b0403883f3100a1fd41fd82c11df22a7466e81e7027237e438e86ff069a0afc6778d0307ca039c41c8e4b0522165c35e8a9909820dba090c0b100fa075c563812115821b345448b2303b60fbc5cb41218d9a1f2c058cabf15862b1c03e81d701622a241ab8e0d06e222841b98d2702f2048477c86cd1ace314c1c185110b8237e422986bd1cbe3a0c2f280c10fc622fc66e88c1116e24640f38a950fa2183c1a68c691292392c5078c7f1a5e1e6412f84c1057e0ddc3018a990d820cfa0bcc72b0fd102c65618ac700fa075c26f8b0a81071d7444b407d83ae01f45638ac3157e04bc041409f958e13c4058809f0195056e18e83170ef5020e041880d158103e64a5880b0bb616ec4e188970ada075419e407d958a03e41ab8d670106075c1b58c53070633741a683e510722a6407384091c1a2b1c5608ac30b8237e44d28b130bca282c4e18e4b16021a1c3668ab90fea201449387d50a3a079c74184a1157e2a9463484f11a7a3b5c325815b19de0a442918d4504661eb472984f30b0a05e426188b70196397c0f58b9b13260aac04e81bb044a0ec403e805706cd07ae77c8a950ad6283c15f417983ae3b5c5638ec300b61b844388ef10c6612fc77c415b958213c40ce8165092e017438e8adf0c3e2e6c54a40f98106075c1b586cd158e2b045618a1b1512282c56284bf1529020e56381d71586020c07c8ac1157e04be0c784350986062c1d840f9810607ac090404b958213c40ce891f092e10a40b08adf16ca03e4025412186ae314c1c18d27018202342888d6715320de42048e0d0b8237e44d28b131d062b1c0eb8ac109e2257c69e8ac309be2afc66e86770a6e31a402c87ad08b21a1c7258e5309e616141ce81211df22e6c4c982aa82432b1476b8c530c320484346812f0c4e0ddc333412188821b8420d832f070a16447788ec310e1020e3668ac71586075c26f82d503d62afc0c78e5f04de142c282850f09423b5c13382630bca27fc725846901060dcc2618013076207ec0b0818b02f1020e0eb8ac309be2b1c2508abf04de063c2f284691cbe0ed42f280011586075c26f8abf04de083c56384a1158a125c02e8161024e0ac4045808314e608240a8837b102e0ea44e18121079e0e9c168815b007e014c385812d02550ed60368435158e075c5628abf1c96137c4ff85e51dae05e41da881681b327f406c41c39266070a234c2b10b72227c3b382a78542025c37941798bca1ff477c8ac51386079c54a89271432283c27f817908d204fc0a9876506f60a9c25987a501ed11a666e8c5319de)))) (q (q (ReplayFast.packedGroup 6 0x25d44bb407f8ef60b441558259138101f609484fd05c625b41a4848709b100fe02e803f025a04ac4e0406780ce03a40134067804e03245628965157a062c6fc8ac109d6314c1c18d270182023469e8c67104e14e4215898906b2269c21d851106f20b941ab8e83062e392c0d884f30b0a019c1ce8e5f03a9019e55e8e4b1d0601f40648d2718a634f4633882706b2009c562896503162b04561806909d614641278ed502622b042788165052a125c2508abf09be359c3418215053203ec101818500fe142c0338373011605a404d83a9078a0b6c17482ff024a028a098c1311d860782127c07d05c2009a0d8ca670f5606e470640a388ee028a098c5390856269c6fc89b903ae1a340dc862680fb009c5628abd129622743a186710be221d403e412f89e606c2094cac1093e05644e4851a80d3009c5628301004e03a40648ac109d6314c1c18d270182023469e85390856262428883791bf20b941ab8027158a259428c821d175221dc43a8e0d134a08f4741807d025231a432989a70f56093c6fc80c9158a08747068d271a7a314c29c842b158213ac013812918d2194c4d387ab12ca2ea443a887715862afc0348131047a01f47418383018202344c489a519de3374148851106f20b941ab8519025e359c76186671cbe01d2127ced51d860932094c02701922b144b28ba910ea21dc3668ac30bca2afc50a80a504b204c411e807d158204a433b8037000a0d3c16880e30b4602a42a2413181922b04562821d1586137c0138abf0a6e1b3450a80a512ca09644e08ba910ea21dc2f28abd100604a40118005069e213c37883650c5219f419488a1113e0ab42b080a900be2d34208832a8253270426f85ef025101a60648ac109d6314c1c18d270182023469e8539085626246fc8ac5043a38344d28ac309be009c55f85370d9a2854052896504b227045d4887510ee14441bc82e506ae14640988e83049e032456086cd1586009c56289651752096443b8875142a029455f8e83026213ac62983831a4e03040468d3d0a7210ac4c48df9043a38344d289c10a220de4172874300fa392c33b866d1cbe14c407187791daa01a2127cc690ca6269c3d5823d00fa093c560802700e213c42088b64849f3b54761824c847b252450f413181922b042758c530706349c060808d1a7a14e421589891bf22b1410e8e0d134a2b0c26f8027157e14dc66e8965175221d443b85e50a220de4172835719de146455e8c6709ee209c40189a70f563a0c3a1867d00fa1cec0728e5f1d8601d2094c62f05062aca071c551031e128438280e28193032456241198bca167444f858e81932b0c3ea8121004e259406885e5142a1b345d484670bf62034064813904b220ec43c8a0b10ea205c2e68abf15822af44d189c10002080c0c7829b056216742c78319014202d440287f5023212cc14584a914b604a405088cf159a1ac43d483c282530b1c548812905a60b3c31882a1111a132c447811711a208f442541299582093c193812902620eda01fc355007e1a0203ac5dd1bf2189c0bd8074847b08f435840699d86057c03441db9d06070c6fc8e4b0f56167c533878303b50bd64b28a871076222c2ad82fd1086263c06a41e18156149c0f0417582ea2af210cc6e10b0a0862175c3cb078a06cc27e866e80d3016c034419980b616140cc42e1958a3b0c28c80ab043321c40f0c1e104320b561c2832e858f1bc40e4424d84be392a03ac4f30b0a075402d865f00e9090e0ce8b4308a239c473983bf0772165a0edc5851cca0e74479824283b32af432785b083af157c30640698f061614034419990e202ac0ec82190b91064e70687aa80eb02ac29382d480d32b14761851900d1009e03a8abd03ae06640ed850f0bb22b0c0138ac1158e2afc239819303ae06640ed8075157a143c32d4193897e09cc00988a10612064c126894b036618bc14188ec84e7063426741db95862b1c0eb819907de009c5608075157a176c1f984bf1182091c1ec8abe833301d455e894b0bb6076c401819904421b34041875d0392205c5c340839296176c0cc82210105076e0138ac104e63b0c03a8abd0bb2200c19486cd18a60e0c29c83e510720f4469e8d27085613ac4c48379158a3b5c74185c103b619f47258df91c1a102441189a506ae097c3d589a709ed09ce03a8abd00122b142f885db120621d403ec89d12de1b3409c807c84bf1774533812709e60b820d8ce4b14cd04865308120831727f4187417f8a4209144e54027804e075c0bf800f158e0fbc1b083d9157d05fe03a8abd0bb6009c2dd862914fe17c44a58903126a23a443a880b040e00241ad860b086e0bac23d82c710921a3c3c88273158a04e42da41619dda08ca093ce5f0361009e03a8abd1296176c2dd8ac703ae2b0c01384df161622842fa880b02e610f408a8875116d01fe0b0812680d31b842ba4027804e01d455e81d70a1e17643ff85bb0b9e252c3e283df087a1d940e44027958a2afc03a8abd03ae01fc0bf8e0d06ae176c0e18df918a60e0c29c83e507a2062c35b86bd10160ca433e88230b76081c32b817700be392c5618e830a0a142c76b802700d22694580815f1d86016c37081e1065e0e1410c88710b0a397c3c14069957a209c6338c53101a349c66e837704be10cc52f8988804f009c2de82f506aa01a20c5cc530706) (q (ReplayFast.packedGroup 6 0x196c55e804109160fbc56180c986060dcc1b8826b16a2142404f40c7844a02760b0809c814f2b14761851901c5027e178847300860c0c1b983cd06e221cc1d88b5d0e560e241be835106a608fc0a38060808301040418ac10ea61b34591409d870a0cba04cc30710e5010604180410d9a2b1404c8a1514162a5204cc08301e20d5c0188041158a087470686bd1d86026432d8c69094e1b347258df919de359c76b8cdd160a1f542f28265141600fc3e283f1152a1fd440286ff1532283c15f8d03134a165c58087ab14ce270c35080c68133020c58a40418106010432d8abc80832b0c1818abf10e60b3c0218b5d01060f3404c80e9159209ac4de81950c0e1cac04f80c90a12095c14b827d07ee010404e8239014e099411440c9859e2b2455f82f1013e0654299872b06a60d44135804306062d442eb848f139a0e4c1cf80c881d30b245624099958e2b0c1858303079a020c04c8ac909e20fbc07485090a062afc021847310e61b345ae858706a20d4c55e81950492043c102808f00c20e4c11f40e9958e2b241f784f106590266561875f158e2b1425f8098819308fc13e83f6813f135c56440838106027c1648ac4813f020c56280c9113a027a064cabf158e03f42d68ac4811b2c0404640b18bba049c0978198810702c42f9894b0442020c1a381c881632b0c5648abd017e032425086cd01d22b144068ac10536065420984f1157e080c0c7887d111a1c14150850b02c6055c0dd8227014204640fd8a950932285418880eb02360aac44480b107b607ba074c0c9159203f455f40c9957a2b0c1e68ac9158e1b3450a80e9032a104c0768ac512ca0c040528abf04b20cdc4db827501922a443c940ed957a03a456489ad157d03a64068ac081c71e74112816105a9023e1c4808e8197173455e894b0bb617d444b8613021503264b283cd111a077c0fc40898112003407680e0818f3a0c0af8a8b018d02c608f80b0818f016c10c40b1807a0d5457840a3860e073204dc5e7088a2af2046c12714ce13cc0cc407f917a070a023c80d15822b0c01380d1008e2af4003850f157e01a600381910c11011e55f8007004e034428780670536252c2ed81d9158a00fc0138a1512ca001c068850f008e0fcc345820308e60c0c403829d06522c4438782ad02ce001441e816b0a362a0453884d3051200e448e89330de205fc18f822305a6081c53a822e80cf09bc0c884d0808f009c2ed894b14f62b1401385e114a6227437b87d70ec6225a01fc7ed024100ae57a8ac0801710340054007800e21e40138ac512ca2ea2003c007004e2b140158ac913f223a43b6876b05e900ae0158007004e2b144b28ac30bca155407d803f0192179426f8007004e2b144b28047142a1a545d48af91076249c4888abf019621d408a80c709421f442c6403f8192179426f8007004e2b144b28abd157e03ec065826f0a620dc425089ff142a1b3401f85db067500fe133821f067200fa023c5e5056e001c01380c9158a259450a869503722ea457c855504b21b343fe883b157e21d44fb8a2f0f0e1dfc393844f029e04540f685170fa2011c3a7875105520c5431a863b0c5a0b0c515402b800e2b144178abf1586009c56289650b8200ac12c89c0805717940038027158a25942aa85c100ce01a4046805d000e009c5438ac301920dd42f28abf158a2594137829f030a080c000818f15da01fc28583a305560b443bd83c50de2270c2e18877118600ac0d382c705661a4c322815101ee07440e2808b03c60a8416c852e805700ac33a8349068a0b8c24c8a030562227c2dc82a6811b001c0138ac512ca2be45d4883b10ea023400385e5004e0324562896510762ea443a81150fa2230c3668a150d2a01a43fe830115862afc12c855515f20dd405881e901c6174c252858d0de2264449f837b0391023656487970b02265c0e0407f89be2d64480897880fb12042c984bd086101a65628027000e155c55e85db0ffe19f438785bb0caa2e642a78a8712ca1b341098173089e0d7406a813913f613ec55a4067958a009c50985be8097285418d403f957a001c0138ac512ca285434a880b0b9616ba003cac100d2019c1518ac3004e03245628965157e001c56484df007e01740258027158a259443c8ba88097012c0ac814f0956127c50a81090ce60a04277807c809703240348ac300ce2afc0038ac91582137c29b803f00963b542758c530706349c060808d1a7a33741a6842b131238342e08df9134a0d5c72f8e4b1602032456084eb18a60e0c69380c1011a34f466e834d0856262401f8e0d0b8237e44d2851106f210241ab81d51d06001c55f8ac3004e2b144b28ec300b60b842c28783142a0cdc3bc404b8942012a01fc027158a2594437832304362ed2003c02701d2032456282ed0bca019c0348abf0bf201740138ac1113a29ec1518ac312ca137c0e180b5000e009c562896510f22ea2003c07f09d213bc25d806b007e001c0a78a150ce601f2003c0c915822b0c26f853707460aac4048ac109de13a42788ac300d2009c562896503660bac4a488110a26001c24c815480ff2afc2fc80c91582009c56184df0a6e01a403382a3093e0e8c2f281c3158a259403f8ac100d2019c1518027113a127c1d185e514f62b0c562896507960f1437881b3165a2044289802b0932121c24d82e30cb2) (ReplayFast.packedGroup 6 0x1294171884713ca0bfc09d848f0695028e331849305c6279417f409b958a29ec01f8007157e09bc6818d01021e026c16f857b006a22742a4409b92ce29ec0968abf15821a5444e854901fa28540da821e806b001c28780690bca019c403867c805f00d40178ac30126020c0048abf04de2b140518559079a24ec04d816281472b2444e82f6813724ec07980d6806b00bc5618083157e09bc1e68168805f00245618ac5142a00bc062802f12ca20ec55f804304de024c1e6808300de07d408580c301960094454402f957e09bc04988a1079a020c5c1802f04f62494364807e805f11cc021830300c2030c39a40099586009c1e68ac5158600240138abf1706034c017847300860184013804308e6024c041826f01860c0c18f402f9586055c00480a301a600d46818d010e7e1d144b786ad01de25bc55f80270166064401a8093010609bc6818d010e7e1d140838135057204c4432809b01b206b45ad8427126200ba077cac114fe20744a68a4f0eda1dac1f085010ce1026e05f809a81b303c42e2867081a7055c5618009014600d4013809301062afc137896f0d5a2afc34c804312de340c680873f0e8a2e2403781f501a621e42ad89fb07c219c2069c0c3063e06bc5ad89bb02a5030e1c380d310f601dc084406f82fa0b441a785d0806b009c0498083158e2afc1378b831a02106426f839506e20ec40d681af034614d45628035079a1a64070807700dd028e0048b83004e020c5618093158e2afc1378d011592106426f839506e20ec40d681af034614d456282af006a028c1e68ac28147038403b80d900df0c140e640358a1e0fbc1864009804e020c55f826f158605b45628ac3004e024c0418ac7157e09bc0f88d031a0207dc00484df006a02cc2c483c702cd00d65618093079a1a644b783ab00f60412004cac502ae2b0c013809301062b1c55f826f1a06340439f81f702b2041c0048ac502ae2b0c013809302be07d44b7881d079a0b445bd4009806a008429b85f70462206452e855909ca2af40a881ad00de0f344b7800901c21ab411585e7016a20da01ac02715860f3455f8ac3004e055c562815902b62b1c0c6819103ea024c0518d031a0207dc55f8ac3004e2b140ac808304de041c0ad8ac7031a02cc0c881f5012607c40b0850d06be0ecc1d682cd0a6a15bc55e8ae9006a03c2051c0a301de030c25188790b8e19c20b6cac9079a05a656184df0126059e16e83ab01e6058e03d81f4826b2afc1378d031a0207dc1af81fd0a1a1812037c027158e04d403781fd078505865238abd0be611120adcac312de0f34082886516fd04160fa8ac3157e2e0c680804305a20ebc082815a82bf2b140ab8a7f02b2009c0418abf04de2b0c118896f041905660ab8ac5158205642ac896f103905665608ac502ae009c56181591586009c55f808316b105660fa896f103a0f3416880d682af055c56188a1004e024c0418abf09be2d641e683a902aa07d20abc89d1591055607982dc82a729fc5604147913a2b22098cac90a9218e45278426825b079455f412b929615a42dd864c825319f4549412791420bca092cac102a60b5a091cabd158216ec2a98b3682432b04278895e82371e245604119959229fc5a94115860611cc2e940fb92f6009a00fc76914fe00c400f8007012607740038031022a2142018c031007d007e3b48023003e29fc07d811909be2afc0a7892e81f7009c386810f01f62afc23985eb0d4904664178ac4822b09fc55f410f838e158a085c0bf07cd042629a80e081e3048c1e380e08167141c14240a384e22afc17d80b3110a010c0a58473014503b655f83210746053c42c81a50421034607680e2813b009c5608a8715e62af439c85d901d62b144a580ed02ea1c3c38986651185011e438809c807f1f540688007004e179402380f1047a1b3401f850f0f8a190c50581e713861fd456289270e6e2594353845d051618ac56a403f958a179436687d5008e03b455f880d158201a43e287f51416190c0138a15047a03c44b2803f0d4e10e422e89c3124e1cdc41b828b0c5503de55e894b16d903c644f8598808f2b0c56285e5000e0344023850f1416270c0f38027047a1f5436687c50fea249c130875d0eb6136c55f86f1142a145456085090a06259439b86a701e22b5414584f1057a03dc157827281ef201c130875d0eb62b042f280070606009c51d82fd10860b4c4df877b02ce1fc45688236808f2b142f286cd0faa011c3e287f5000e267c4068ac107e609843ae8a0b0c86009c11e89650d4e270c078c027142a2594345803f124e1cdc145866101c6210c2328a3a81db2af4401867c81d72af42ec820081d305bc0b685451605038e5aa802681a3034401340c98b820102027c2a5009d027e284848f16750276112879d0139010602080e30192020c04f826515810326564875f114e152a04fc09f0106038c50a86cd158a119c4b28a95107621d455089a30faa180204fc041157e020c32d8abd15860bc41b9826b0a66027c24780c881c7020c0718b151591038e0718ac101060992071cac5010603c41ab803101c6087470686bd0cb631a4253804111423b5c3668df919de359c5618e4b1cbe337458280e901062c52074c5e514162034338803f15722a541f889490fea1bfc5078a991a060afc121859703b5038e55f8ac70106))) (q (ReplayFast.packedGroup 6 0x10c4a0802502560b3c2d3803a81232b044178ac480d721940a388448037006c43281471089006e0a3804100362b0c048806b004e0e8413b86b5158215641188a7280d701041818873158a026c560801d018a14da01dc01f157900761188091019603741c988250b89006e5618147003627e401385c1008211cc1e68043158a0184056806a8037051c01d80b9080e032c40b8ac1129224fc4e186f100360e8435a83310ab217043668115060604c41418ac50f8a1ab455d401b880e2b04013827f0b820c0c098401981922b0c04984df0de2007400d84190032184c5cc40d981920c1443c84df157e10641d880d901de0fec5d48ac681a317cc3e2408b808609fc561801101260f3420c83e28103020405d808b09be025c1f640b183fe02c47618565046500d604980d11591005e02085ee8023004400b80348097050409e804a810709c40418b8a8163041407d828e801f02c4007824c811b0234007825e81db010407641318082072a044c0bb011104b65ac8ac2825701042e9404f8086013a08ac08302290496405812a81c7038c562411f96b22b0a08cc13f02490446007840e818b137c4968ac880b3140c062403f807e0162087c03f02b9042e1818006810b33bc1998084820b04141974083810600fa020c041007d042601f8d2718a60e0c0604107804e1464562410588ea003c1c2406b80d62b22023c00f008d029e00780a6818f003c063408f801e023a07dc00f04c501d6007807481ef14b456440f3801e0fca01bc00f006d03c6007820480e3003c03840ef801e2c2a073c00f096d03765008ac881b3003c3a340d7801e175a065c6fb159102e63b88ac8815b25bc564409f801e133203dc00f080500ee3b78ac880630f4c210400f801e2b0a00cc2350086007a007c00f000e032426f8093157e21ec13f8019006200ec04b823500860db400f406b81260342028c851163500ee00783cd000d00c60078007079a03240078007006209c4049836d09be2af400c83ab012e01ec1558abf10f600ec11a853501660384022804f0a820284103404f880222341c84031806214b455e4031848e2af200cc0c9001e001c04984df0032214413f8abe803300c445380c9001e001c04984df158a25bc13883cd009e2b140078007079a024c1388051017e006429d810b00862afa028c00f10ea21dc0038abd0bb618a43118a3e809f156c3388025136e252c55f82d101862af405f83ec80630dcc4b088a70192003c003809309be17042f283cd157e09fc021887b080205f400f8abd118218a44a586230c361bec3e485ed1169007e1468446803325bc0038699079a01bc4db400f8032003c560876914fe2274035400f957e013c00c8ac100a2009c5628ac3003e22741c785590bca0c0c2488031001e10b423984c90b822d644c983a30556204433c409782aa0eaa028c04f03360142035cabd0be6035a027c04f00322b043fe87690bca12ba028c01906c22b02027c01901b90126493833480332b0c55f80ef01b22b1c00c8a7b158a259c05480af05da179444e80b5142a1b34180823d0192137c181800f00d614dc024800f0192006403580ef01b22b1c53d8ac512ce02a405785e5113a02d450a86cd047a137c37881b3078a270c59685c310ee013c22687df01ce18044d9814315b60cd440b8acd0576025c547404983960a0c13c89b30cf61f143b886a7100e1fd4192809f09522b544218117057a1134388881f01722d7200cc6cd003100f61e680488033036400c82470a59006644e80ef158e29ec06485e5158a259c0078abd1586137c00c81a707ba0f6c1fa8577123a1bc41ea803d0df605c200ccabd1586065406484df00322afc20c827f162e2acc17885ff07620ff4056403d841a041c116846d04a600f41688520809309fc0654019801e03245618abd032a024c26f801900360074028811f009214cc0788abd01922b0c0ca84df12c22c5c55f40f189aa04445398abe81b3003c00080d90a4a2afa077cac3097e2584007837302f22afa064c0c9007d03ae55e894b0b61036606c829b053e0376560876914fe2b1455f80fd0895036656184df04aa097455e85f301ba036455e40dd804e00fc4a580fb0ade22740d980dd01220c0c55f89ff032d037655e8ac314f615bc26f836d0412054406e8ac313262afa06ecabd0be622740d989030606137c4ed80dd175e2b043b480d681bb227455e856f0be6137c06e82d305a214a44908a3501ad03763bd8abe81b3201c44e85f31296247436686fb0c461f3206bcac1157a03740d540d3889a2b22068c27f029e14f4270892e819714dc0e540c588e21372059c65701c102be2f28ac501d6034204dcac912de046201acac3076202ba017c1cf051100265618abf1a0634041378009005e001c01f80b3005e002456180c5005e2b14004896714f6001c55f878d0f36026c07e803501c5026e5618009005e026c562896714f62afc003803f060611cc1378d031a021cfc3a28b83171222743df86250d5a15645278921175e0f8416881b30bfa0c9a062c09b0ed22b02059cac909be143c03388070166073c54384d31582063c16f85e50cfa15ea059cabf158a001c1818ac912ca285407e820303e2340c68081f70f1a1e6c5c18b8901c60ad40b781f5074602cc56480070a1e1a5437c8ac100d2179407b40b38cc6) (q (ReplayFast.packedGroup 6 0x6e0188c6919ba0b140648d27005a007c016801b157e00c455e800301920f3402a80110019006e6298abf03ca00c46348cdd058a2af400180c91a4e01f400d803f06ee34ec3f982a300e209cc0b28057173612e2016cabf00622af40018d6700fe143c14f85248037000c55f818900622af42f28cdd18d22b145638a870606124402e86cd12ca2434054816b145e25b42be802d06ee0e8c00d8c528063176c018403380de0112018c03100a2014c55f80c9000609c42e0804308e62b0c26f83cd010600cc03b806080a701440298abf00f22b0a029c0071581014601880631582001c01380630e722b0434a8a8700a6202c0018051158a032428787bd1586137c55f84730a4a064450a896501fa09bc032866307d2027417182b509c604341b1406380c6001c001850f1016009c4a58ac512ca28545618abf01e601a455b40638192349c04080631a7a03242758c531a4e14e421589a71a7a349c55f806909ed02066b38081003d001e0a680070fc61d9407c408187a618ba028cc5300060324693805109d601c469e80810a7210ac4d38abf00de13da040c0c91a4e359c00f834d19b9018e62980030192349c2878d670b66007a028cac309be009c0018ac515822bd4160812707de027a018c94b158a00c42b980811582202c043802701d209a45108847150e1a544b280da8063000c56280c91a4e085401888a11586018c06488a11586137c04985c1079a025c1d4800300a22afa031cc53004e28544b28289039e022c25f808d00060a240e78ac50606252c4058ab7121a040c07f82e30682116c22a8062811b007c29c408b842a03246938ac11a76022c41e805305962674215853881172b0434a880b0b762b144b288e301aa06dc11d89c7028a1c3a043c08115821d844a580bf017602f4043800305822b02043c07b0006228456184df01ad020603880c91a4e01fc00f800107a618ba038c003158a2bd41f782c100e22b0a03fc0011acd014e328812480a3024c13f899300a100c6029821500620404001850f00ce2afa018c94b0192349c03d86cd0062007a029cc67042a252c0648d270002014c00f807b8fc6245a03cc0030b820c0c06484df007901d624b8149065501ce55e894b03b101be287829b00cd01b61ab812e80d7064430440259a4e10ac012807d1aa2354c5c4879b0495014e66e82c4809f3b54023404d802a230a025c69b0eaa0e3437280b08093110c5628ec30a3218fc0f580c6808b2b042dd8ac712fa200c560843f0096230a020c4df062500ee1d188108053397c01440358d9a1ff4393403381260f34070401b8bca047400d80c9011500b655f814f105100a60ea85e88043392c72f819c803f2b0469e846e803310ac012400380062afa007c28301a1000e5628003037a25c44b9807e801b2b0c20c83b101020a82003c6cd0b4d000e01a80411586137c003827f0126214400380411586106400884df04fe024c1e6804315f600a4001802105be01e404a801f15820e9455e85db01861f8c4604003874601040038ac309be262c20c8003079a010c0068373076210040f9817d035e0aac0268033019e01ca006c3a3000e37e4043841506d2010456184190022137c13f8093079a010c04b801f05562af42ed86cd001e10843088019000e2b0c1e68041012609fc0018011157a1b3400784210c221064021800d1586001c0208011079a09fc55e86cd001e10846b388031a4e319c06680c102d238340218df9019e0f4c0298cdd0f3233bc54c8b05134a01f43d58e831d862b140208d270cfa2e6429582411cbe01d2006c0e1001a01143da4029843a2b1200ccabd0142252c217400f957a010420c827f01260f34021853501c202cc022804f001a02841034003800e010456180350832004426f8d27001e33bc20686d304fe024c6fc8087079a392c0148879005a00641d882a1025a0da404b816901022b1476182ab18ce192454a800319ba129c7068415142a2c143cc80d91dae120421982671d0626946b385e500fa1eac046882300d6270a014c00700822b0c01a841909be09fc0218049005200641d8812d007501ae30980ea8093010426f800704fe024c1e6804301c201dc428803b93160e8c0d481f2806b179400e40199586024c26f8850801f06140c381830da6001c020827f1586024c1e685e5003a137c00883b1012e262c428806d054206a415582b1158a003c1fd896512e601ec563881709e2270c00c8ac0801f001c6fc80871ace01046938cdd05ce0304561809304fe179400e8011079a137c04b804310a2007c63382c50f322a641728abd1d862b140368369129619040768137014a2e647418ac11a7a13ac215899d0876003c278871f0069003e5638ed50a322b640c9800e806b02dc42a8b4a804b26744d38d67001229a200ecabf0037051c00d806b012201045618007158a02b401a8043079a01bc3668139003a21e443b887501a62d142a484e104b600ec4f88a19004a024c1e6827f00860f2405a833501bd009655e8831066a01244a1891c803b006c3668ac5015a04e41288919152a156c50c809b0036001c035804315860f3456280ad00de024402080350ab6009400e82ab12320a1c48b81a70d9a04e435680f707c2102c3fa86230f89026e2a4861504b620dc3fa80490f9900ee020892f02962b1404983cd04fe) (ReplayFast.packedGroup 6 0x2f2801d00022af42ed8001157a0024003800501922b0c26f894b0006170455f803d15821ce40ba804c8013000455e8005158603240018ac71006001c04983d509be252c0048ac10b761d840bb817500be002c0e784e709da04642e6821711be1a24171866b093a06fc40f400b800200245608abd158e2b0c00183ef1296039c144850f00f500260028ac300f22afa003c3030005001600183031586002c0068ac5000e0fec55f80a90b82000c4c984730192137c0008abd1296200c2e78129000a2acc00b800e800f001c561800b001a009c07a8001004e2b144b280a9015d001e561800b0192349c0008c67019a03041e885c11bf2314c55e88270a721e6435b802700e6041c26f8e4b0032000c741850f1ace0d5c55f8cdd1532002429b837708a21cec761805b000e18bc1208283003d00360008abd0192137c4a580030b820fbc27884bf01e60a241b883730a061424009810b03662afc23982730e5600e447681f3063e2c24122808f0415002e0008abd004e252c56080150d2a2a1c091400180162afc001800100aa0032005ce5f0002000c6298027020e04240108abf06ae10b42878d67003600a454c8ac3000617040008ac501921b342f2842d0a1e01742488303031211cc50a84df132600442e080030002062406486cd0bca124402e842d0a1e264c26f800b0a12140c18180191bf23a0c1418a25041e204472584510f0616141ce802315120b044ec811f15821bc409840238192000c2f285c10d9a0c0c00084911c96062402e842d0a1e264c26f800b06ae00646fc8e831c1a11f43d58a671cca23cc1c08023084a00945b140239daa1d5405340118f8a22fc40387151582004429b886f0baa01d4011834f152200ec4b681b3005e198a012c01301e10086084810718a600040018e8316660ff41ff83ef1d863b541ab80210dc2016c0148293157d0086000800307fa2ccc1ff80270b8201741ab83ef1daa3b0c22a844908c204240838c53003237e47418abf0526359c00d8a990876008456082a3002221bc7068025003217046fc8e0d0f56000c1fe8b3300020ffc14986cd0bca01741ab845508c6397c7418ac309be264c00588f31cca299c72540258f56011c2ee802480530324693848d003217046fc8d670036114c54c8008804b01b42c240118bca170400180c91386151c3788ac309be2a4400840218d9a08f42f28ac5150e1a543f188bf022e270c3e887368037032469387990b65004629b85d4801739c473983bf0ef20bbc51288bf0f8a2b0440385d480130b9421d802880032afc0048001004a00440138a15000611cc137806f03222b0434a890f0069002600180250a1e2b145618009157e1fa4037802a8013143c0cf81a108c60442000c02500061b340088027158a259401680a900020e8c15a8009039e2a1c099400981c600cc55f400180222b140138965005a02a40898025172a000c2878009001620f45bb884300620ab400d80111586000c01282b508be00c40138ac512ca285434a8abf0006120c247850f0b822b144c98203000209b405182aa80372b040348abe8017000c012850f00222b140138965139e2b040348abe801300642e08df91c1a1eac0648d2719de002c206801118a614e43cc86b706ae1af400d8c69066600940048481086610ec2ee80211daa000c2878027158a25941818e8312ba0b8c4e78ac11a7a01a466d80e50c4e05ec2798585073a392c1f58e5f009500ce287806f0236019a018c02500062b1428f8abf00de16a4225402d804a000c07e8abe804b17046fc80191ace032401287fd158213ac55f801b18d2349c677801118a633741488d3d0c2e26e42af800b081a14e43cc86b715320b9421d81810042000c2398027158a259450a8303020e3a0c5618e4b09be0cdc29b81d71cbe13cc7328585073a007c1408279005a2b0400180c91cbe00642e08df903ae137c00885e50a6e009c5628965142a0cdc18181071d061bc44e1886f0c4e0fac34d83811d860124023838d1daa0dfc2788b64805b2a440fa82ab02423b54370802d0eaa029a016c01b18d200446298cef0b8237e40648d271d0623cc1f583bd05f1007e761801e804b2afc00885e50d9a009c11e8ac512ca2854001830301921f1414187d1004a2a1c34a87e309c62b0c4e184df0de21cdc02c849301aa1f3c171896d06820f741074025802233bc6298cdd05222afc6b3801b18d203246938ac11a7a13ac30b89b90b8237e400c855f0192349c005840d0022314c29c87990d6e359c54c82e5087606040108ac10bca1b343e28283004e041c7418ec300b6007e5628965142a000c2e08303003237e40648e831586392c26f833709562ebc0eb8e5f0ef22d742798e650072161447982730156013a00dc0030bb6006c40180070b9e034401b8abe80372afc00d80330005006e00180fd157d004655f800305e200360648ac300220f340064019958600c46348cdd058a17040018abf08e62af40648d27003633bc582801f003200c46348cdd003633bc5828abf157a03242e084df058a000c6938537005a359c03e8b830f1a07d408982d1010a314c20c81950131006669d810f004a006413f8043079a10640208d6700fe166c0e981cd0a1e14940448306805b000c0188abd157e143c035401f9a4e2b0469e84eb0031))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000800089000000800900020000000000000100440a0000024000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000800089000000800900020000000000000100440a0000024000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000800089000000800900020000000000000100440a0000024000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [50, 53, 77, 79, 86, 90, 100, 157, 172, 175, 187, 212, 215, 219, 235, 250] 0x4000800089000000800900020000000000000100440a0000024000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 25 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 = (z 0).1) :=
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
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 39 ≠ false
    have hv : Q7.OrbitH7.ext p d 39 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 45 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j2.mp hpred)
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 86 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 ≠ (z 0).1) :=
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
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 106 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j15.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j3.mp hpred)
