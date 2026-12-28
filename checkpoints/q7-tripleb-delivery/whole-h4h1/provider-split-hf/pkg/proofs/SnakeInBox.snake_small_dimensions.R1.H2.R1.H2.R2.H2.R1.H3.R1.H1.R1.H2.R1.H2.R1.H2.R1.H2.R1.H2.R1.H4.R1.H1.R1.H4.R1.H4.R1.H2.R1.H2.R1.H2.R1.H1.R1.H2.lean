import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x149e8c288)) (leaf 0x1d62bc5582b)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x2023f4768bd))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1e635469893)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xe65c5250)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x2b9)) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1ce1dc33863) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1722644a889) (leaf 0x11762726c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1646c1580)) (leaf 0x1762dc59893)) (.fork (leaf 0x1be17c2b84f) (leaf 0xda1ac1682b))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x19a2b44680d) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1d63346584b)) (.fork (leaf 0x108a0f) (leaf 0x121892))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x2023c4778e9)) (.fork (leaf 0x1822844e899) (leaf 0x1346614c0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x1576a7290)) (leaf 0x3b85f0af1542984702e)) (.fork (leaf 0xf616c2981b) (leaf 0x12222408809))) (.fork (.fork (leaf 0x1660d419823) (leaf 0x1ae34c63857)) (.fork (leaf 0x2022043c871) (leaf 0xf3de0258)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1aa33462845)) (.fork (leaf 0x1d61ac3184b) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x125e44274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x176ee65ca)) (leaf 0x17e2f45d8b3)) (.fork (leaf 0xd219431825) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1d639c71863)) (.fork (leaf 0x16625449883) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1be33c6384f)) (.fork (leaf 0xf21d439835) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x13f677282)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 43 7 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 15 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(start h 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(prev h 51 4 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(inc h 47 6 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 45 [41, 61, 13] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 89] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(prev h 56 6 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x14f69752c)) (leaf 0x1de2c4578ab)) (.fork (leaf 0xc21642a849) (leaf 0x5602c))) (.fork (.fork (leaf 0x820c416829) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x104a07) (leaf 0x12a8a4)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1a631461883)) (.fork (leaf 0x1d21e434865) (leaf 0xb4d62234))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1ba2744d895) (leaf 0x11e635270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x16bed029c)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xd619431843) (leaf 0xf61ac2d84b))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x116a2b)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1e61dc39863) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1e638c59873)) (.fork (leaf 0x1c62cc51883) (leaf 0x139e6c280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x15e6b5294)) (leaf 0x1622bc48831)) (.fork (leaf 0x10615d) (leaf 0xee15c1b817))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1c23646b899)) (.fork (leaf 0x11e23445883) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x19231c62889)) (.fork (leaf 0xe21bc2782f) (leaf 0x11f80e))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x1e23bc758af)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x12d653278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1558fa)) (leaf 0x1822f45d89d)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1ee3a473867)) (.fork (leaf 0x1aa2744a815) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x1c2344678c9)) (.fork (leaf 0x1ea1d432835) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x15e2b4558a3) (leaf 0x144e82502)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(prev h 45 4 (by decide))⟩,(up h 87 [88, 85, 119] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(filled h 21 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 17 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(inc h 53 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(conC h 10 (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(inc h 49 6 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨(bitC h 45 0 2 (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x14ce9228a)) (leaf 0x3b05e0b015a2904602c)) (.fork (leaf 0xc21642b849) (leaf 0x2023e470881))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1aa34c62895)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x129822)))) (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1101bf)) (.fork (leaf 0xd219c32849) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1762744d893) (leaf 0x11a62d26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1686c929a)) (leaf 0x16a2cc52835)) (.fork (leaf 0x1021842c851) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x19e27c4788b) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1ba3346588d)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x13766727e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x15aeae292)) (leaf 0x1e22c4578ad)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xde13c1780f))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1ee35c4b857)) (.fork (leaf 0x18624c41803) (leaf 0xf7de825a)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1ce35c648c7)) (.fork (leaf 0xfa1b435865) (leaf 0x11e80c))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1da3ac668ad)) (.fork (leaf 0x17e2844f81f) (leaf 0x12964b276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1538f6)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x1ca1b434865) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1ea3a472865)) (.fork (leaf 0x16a2744a893) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xf21d432855) (leaf 0x12681c))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1131a7) (leaf 0x141e7c4f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 44 6 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 16 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(bitC h 30 1 1 (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(inc h 52 5 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 102 [101, 110, 70] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(inc h 48 6 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(pinD h 58 1 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x15369f28e)) (leaf 0x15e2ac4782f)) (.fork (leaf 0xbe1742d84b) (leaf 0x2402803004003004))) (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1b235c69857)) (.fork (leaf 0x1021fc3d86f) (leaf 0x12b8a6)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1aa334628c3)) (.fork (leaf 0xf61bc35863) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1d638c658ab)) (.fork (leaf 0x17a2744681d) (leaf 0x12263d272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x150870)) (leaf 0x1822e45b8b5)) (.fork (leaf 0xe619c31843) (leaf 0x20238440861))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1e63ac728e3)) (.fork (leaf 0x16224447889) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1de3446784f)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13be704de)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1616bb296)) (leaf 0x16e2d459893)) (.fork (leaf 0xfe17c2d857) (leaf 0x7a0d416825))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1c23646a859)) (.fork (leaf 0x15a2744688b) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1d236464889)) (.fork (leaf 0x1de1bc3582f) (leaf 0x120810))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1de3ac6786f)) (.fork (leaf 0x14227c4e891) (leaf 0x13165b27a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x15787e)) (leaf 0x17a2d45689d)) (.fork (leaf 0xee1a433847) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1ce31c53867)) (.fork (leaf 0x16e27c4b893) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1c234466851)) (.fork (leaf 0xee1cc33837) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1762b45582b) (leaf 0x1448d8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 46 5 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩,⟨(up h 45 [46, 47, 37] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(inc h 50 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(up h 119 [117, 103, 55] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x14be9028a)) (leaf 0x1da2c4568ab)) (.fork (leaf 0xb215c2a849) (leaf 0x2023fc778bf))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1e635c69853)) (.fork (leaf 0x1021e43a869) (leaf 0xe75c7250)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x63e)) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1ce19c23827) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x105145) (leaf 0x1d239c72869)) (.fork (leaf 0x13e2744d893) (leaf 0x11862926c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1656c3584)) (leaf 0x1e62dc59893)) (.fork (leaf 0x10aa13) (leaf 0x720dc1a833))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1ba3344e85d)) (.fork (leaf 0x15e27c4888f) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ba344668cb)) (.fork (leaf 0x1021c437851) (leaf 0xced96242))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x2023c4748b1)) (.fork (leaf 0x1c22844e891) (leaf 0x13f8ce)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1596ab292)) (leaf 0x2f8580af1542984702e)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x7a0b40e80d))) (.fork (.fork (leaf 0xea0e41a833) (leaf 0x1ee37c6b857)) (.fork (leaf 0x12622c41803) (leaf 0xf5de4258)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x19e324638c3)) (.fork (leaf 0x1d61ac2582b) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1e23b4758cd)) (.fork (leaf 0x17e2844f88f) (leaf 0x13b846))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1528f4)) (leaf 0x17e2ec598ab)) (.fork (leaf 0xca18c22825) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1a62cc49883) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xea1cc32855) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x140e7a284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 44 4 (by decide))⟩,(up h 86 [85, 88, 118] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 15 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(finish h)⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(prev h 51 6 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 102 [101, 104, 110] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(inc h 48 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 58] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x14785e)) (leaf 0x17e2c45782f)) (.fork (leaf 0x1b21642a849) (leaf 0x6a054))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1021f43a86d) (leaf 0xee5d5254)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1c632c61883)) (.fork (leaf 0x1d61b435863) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x107147) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1ba2844e895) (leaf 0x139842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x14f8ee)) (leaf 0x1ee2fc5b897)) (.fork (leaf 0xe619431823) (leaf 0xbe16c2b853))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1d639c728e3)) (.fork (leaf 0x11218f) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1e61ec39853) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x13ae6e4da)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x14b866)) (leaf 0x1822c456831)) (.fork (leaf 0xc217c2d81f) (leaf 0xbe16c0f81b))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1f23646b899)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1a232462889)) (.fork (leaf 0xfe1bc3584f) (leaf 0xc758723e))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1de3ac7386f)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x12f65727a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x15687c)) (leaf 0x17a2ec5689d)) (.fork (leaf 0xee1bc34867) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x16e2644b893) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1c2344668c9)) (.fork (leaf 0xfe1dc39867) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xee15c29847) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1762b4558a3) (leaf 0x145e84506)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(filled h 41 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(pinD h 54 1 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(pinD h 50 0 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x14685c)) (leaf 0x3b05e0b015a2a85202c)) (.fork (leaf 0x1b21642b849) (leaf 0x85))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1ea35462855)) (.fork (leaf 0xfe1ec3985b) (leaf 0xea5cd252)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x2023045f8a1)) (.fork (leaf 0xe21a432829) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1e23a4728a9)) (.fork (leaf 0x17627c4d88b) (leaf 0x11c63126e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1696cb29a)) (leaf 0x1ea2e45a8a5)) (.fork (leaf 0xe619c32863) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1be33c4f85f)) (.fork (leaf 0x15e27c4780f) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1da3446688d)) (.fork (leaf 0x1e61ec3a873) (leaf 0xd259d338))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1ee3cc69873)) (.fork (leaf 0x16629451883) (leaf 0x13866927e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x15d6b3294)) (leaf 0x1622bc54831)) (.fork (leaf 0xba16c2a81d) (leaf 0xea1541a815))) (.fork (.fork (leaf 0xea0f41a815) (leaf 0x1f23646b8d5)) (.fork (leaf 0x19224444809) (leaf 0x12e82c)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ce35c678c7)) (.fork (leaf 0xfa1b43282d) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x1da394668ad)) (.fork (leaf 0x17e27c4b81f) (leaf 0x13c8c8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1548f8)) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x16a2744c895) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1c2344678cd)) (.fork (leaf 0xfa1d432835) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1622a452889) (leaf 0x142e7e4fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(pinD h 45 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(forced h 1 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 16 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(inc h 52 7 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 49 4 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 58] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(pinD h 59 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1488e0)) (leaf 0x1de2fc5788f)) (.fork (leaf 0xf617c2d84b) (leaf 0x11620c05803))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1b235c4b857)) (.fork (leaf 0x2022043f879) (leaf 0xf1ddc256)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1aa334648c5)) (.fork (leaf 0x1d61bc3584b) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xd212422809) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13a8c4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x173ee02a0)) (leaf 0x1722dc5a839)) (.fork (leaf 0x1c61cc35863) (leaf 0x1d239434865))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1e6394718a3)) (.fork (leaf 0x1a224446889) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1be33c6584f)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x10f1a5) (leaf 0x13de74282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1626bd296)) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0xbe16c2781f) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1f23646a859)) (.fork (leaf 0x19a2744888d) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x19e3346588b)) (.fork (leaf 0x1de1bc3382f) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1de39c6786f)) (.fork (leaf 0x1822844f899) (leaf 0x13365f4bc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x18ff1862e)) (leaf 0x1822fc5d8af)) (.fork (leaf 0xee1bc33863) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x13225c4a889) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ae354698c3)) (.fork (leaf 0xfe1dc33837) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1762bc5588b) (leaf 0x148e8a288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩,⟨(up h 45 [47, 37, 61] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 18 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(inc h 55 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(inc h 50 7 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(prev h 63 7 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1458da)) (leaf 0x1d62ec5588b)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x2023fc7b8df))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1e635c698c3)) (.fork (leaf 0x1021e43b875) (leaf 0xe6dc6250)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x2bd)) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1ce19c31827) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1d239c728c9)) (.fork (leaf 0x1b22e44c889) (leaf 0x117e2826c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x164ec2582)) (leaf 0x1762dc59833)) (.fork (leaf 0x1be17c2b81f) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1ba3546685d)) (.fork (leaf 0x15e2444788b) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1d633c6588b)) (.fork (leaf 0x1021c43786d) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x2023c4768e9)) (.fork (leaf 0x1422744c821) (leaf 0x134e624c2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610d) (leaf 0x149862)) (leaf 0x3b8580af1542984702e)) (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x15222414809))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ae34c4b857)) (.fork (leaf 0x20220438841) (leaf 0xf4de2258)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x10f1c5)) (.fork (leaf 0x1d61ec3584b) (leaf 0x11d88a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x14227c4d88f) (leaf 0x126645274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1776e75cc)) (leaf 0x17a2ec598ab)) (.fork (leaf 0x1ca1b432863) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1e639c718a3)) (.fork (leaf 0x16625c49883) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1de37c6784f)) (.fork (leaf 0xfa1d439855) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xea1742a845) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x142854)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(pinD h 44 1 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 15 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(start h 6 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(prev h 51 5 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 2 (by decide)),(pinD h 48 0 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(prev h 56 7 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x15069928c)) (leaf 0x17e2c45788f)) (.fork (leaf 0x1b21842c855) (leaf 0x5d03a))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1021f43d86d) (leaf 0xed5d3254)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1a631c61883)) (.fork (leaf 0x1d21a432829) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x1da3ac5586b)) (.fork (leaf 0x17a2744d81d) (leaf 0x11f637270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x16ced229c)) (leaf 0x1ee2dc59837)) (.fork (leaf 0x1c61ac32863) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x2023846c8d1)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xf61cc31833) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13a66d4d8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x15eeb6294)) (leaf 0x1e22c4568a9)) (.fork (leaf 0xc217c2d857) (leaf 0xba16c0e81b))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1f23646b8c9)) (.fork (leaf 0x15623c45883) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1b232463889)) (.fork (leaf 0xde1ac3384f) (leaf 0xc658523e))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1de3ac738cf)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13d84a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x1857032aa)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1de39c71867)) (.fork (leaf 0x115195) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1a233c64851)) (.fork (leaf 0xf21dc39837) (leaf 0x12781e))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x15e2b45588b) (leaf 0x145683504)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(inc h 45 6 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩,⟨(up h 44 [42, 48, 108] (by decide)),(filled h 28 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 17 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(inc h 53 7 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(inc h 49 7 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(inc h 60 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x14d69328a)) (leaf 0x3b05e0b015a2a84602c)) (.fork (leaf 0x1b21842c857) (leaf 0x20238460881))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1ea3646a855)) (.fork (leaf 0xfa1ec3585b) (leaf 0xe95cb252)))) (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1161bf)) (.fork (leaf 0x1d21a433865) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1d239c64869)) (.fork (leaf 0x1762744d81b) (leaf 0x11b62f26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x168eca29a)) (leaf 0x1ea2d459835)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xea1942a845))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x19e2bc4788b) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1a23346288d)) (.fork (leaf 0x1e61dc3a873) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1ea3cc59873)) (.fork (leaf 0x14e29451883) (leaf 0x137e6827e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x14a8e4)) (leaf 0x1822c4578a9)) (.fork (leaf 0xc21742d81d) (leaf 0xba1540e815))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1c23646b8d5)) (.fork (leaf 0x13224444809) (leaf 0xf8dea25a)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ce33c638c3)) (.fork (leaf 0xfa1b43582d) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1e23b4668ad)) (.fork (leaf 0x13e26c4b88f) (leaf 0x12a64d276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x17e6f52a6)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x1ca1d436865) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1ea39462865)) (.fork (leaf 0x1aa2d44a893) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xf21d42a835) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x10f1f5)) (.fork (leaf 0x1622a453889) (leaf 0x14267d4f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 44 7 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 16 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(bitC h 30 1 4 (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(inc h 52 6 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(inc h 58 7 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(bitC h 57 1 1 (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1546a128e)) (leaf 0x17e2bc5382f)) (.fork (leaf 0xf61742d84b) (leaf 0x3f07c0f01c030040))) (.fork (.fork (leaf 0x10a131) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1021fc3783f) (leaf 0xf0dda256)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x19a31461845)) (.fork (leaf 0xf61bc3582b) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1d638c5586b)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x12363f272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x172ede2a0)) (leaf 0x1722dc5a899)) (.fork (leaf 0xe61ac31843) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1d6394718a3)) (.fork (leaf 0x14224446889) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x19e32c6388f)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1418d2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x161ebc296)) (leaf 0x1762d4598a3)) (.fork (leaf 0x1be17c2d857) (leaf 0x15a29416825))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1b235464859)) (.fork (leaf 0x19a2b44688b) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x19e334658c3)) (.fork (leaf 0xde19c2782f) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1c22844f89d) (leaf 0x132e5e27c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x18bf102ae)) (leaf 0x17a2b44e83d)) (.fork (leaf 0x1ce1a433847) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1e234466851)) (.fork (leaf 0x1ee1dc39837) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0x112a23)) (.fork (leaf 0x1762bc558a3) (leaf 0x148689288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(inc h 46 7 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨(up h 45 [46, 37, 61] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(bitC h 23 0 4 (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 18 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 98 [97, 102, 34] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(inc h 55 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(inc h 50 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 47 [45, 43, 111] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(inc h 62 6 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x14c69128a)) (leaf 0x17a2c4568a5)) (.fork (leaf 0xb215c2a819) (leaf 0x3fc7d0f61dc3785f07e))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3a43c86d0d61a834c61052)) (.fork (leaf 0x1021e434859) (leaf 0xe7dc8250)))) (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x17e2dc5789f)) (.fork (leaf 0xe21a433865) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1e23a473869)) (.fork (leaf 0x17627c4e89b) (leaf 0x13783e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x165ec4586)) (leaf 0x1e62ec59893)) (.fork (leaf 0x1021842e859) (leaf 0xee1cc1b833))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1c237c6b89f)) (.fork (leaf 0x19e2bc4888f) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ba334658c5)) (.fork (leaf 0x1021c436851) (leaf 0x122814))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x1822844e821) (leaf 0x136e6627e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x159eac556)) (leaf 0x1822c4578ad)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x7e0bc0f80f))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1ee35c63857)) (.fork (leaf 0x18622c41803) (leaf 0x12d8aa)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1ae33c648c7)) (.fork (leaf 0xe21b435865) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1da3ac728ad)) (.fork (leaf 0x14227c4781f) (leaf 0x128649276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x17aeee2a4)) (leaf 0x17e2ec5589b)) (.fork (leaf 0xea1b434865) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x13a2644a893) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1ea1d439865) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x14167b4f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 44 5 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 105 [106, 107, 109, 97, 121, 41] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(prev h 51 7 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(prev h 48 4 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(inc h 57 7 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x15269d28e)) (leaf 0x15e2ac5382f)) (.fork (leaf 0x1b21e42c855) (leaf 0x2102202402803004))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1be3646b8d3)) (.fork (leaf 0x1021f42e83d) (leaf 0xeedd63aa)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1d61b43584b) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1de3ac6586b)) (.fork (leaf 0x17a2744a88d) (leaf 0x12163b272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x16fed829e)) (leaf 0x1ee2dc4b837)) (.fork (leaf 0xd619c31843) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1ce394718c3)) (.fork (leaf 0x12223c46889) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1be3446788f)) (.fork (leaf 0x1e61cc31833) (leaf 0x124818))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13b66f4dc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x160eba296)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0xc217c2b81f) (leaf 0x1422741081d))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1b235c4c859)) (.fork (leaf 0x15a2444688b) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1d232462889)) (.fork (leaf 0xde1ac2782f) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1fe3bc758af)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13065927a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1887092ac)) (leaf 0x17a2ec5683d)) (.fork (leaf 0xde1a433827) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1de39c53867)) (.fork (leaf 0x16e27c4c897) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1a233464851)) (.fork (leaf 0xfe1dc39837) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1762b45588b) (leaf 0x146685508)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(inc h 46 3 (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩,⟨(up h 44 [42, 60, 108] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(prev h 17 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(inc h 54 6 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(inc h 50 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(inc h 61 6 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x14ee9628c)) (leaf 0x3b05e0b015a2a85208c)) (.fork (leaf 0x1b21e42c857) (leaf 0x87))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ea3544a855)) (.fork (leaf 0xf61cc3585b) (leaf 0xeb5cf252)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x2023045c8b1)) (.fork (leaf 0xf21a432849) (leaf 0x11a804))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1de3b4758ab)) (.fork (leaf 0x1422744d88d) (leaf 0x1388c0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x14e86c)) (leaf 0x1ea2d452895)) (.fork (leaf 0xce19431823) (leaf 0xbe16c2784b))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1101df)) (.fork (leaf 0x19e2bc4780f) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1da3346288d)) (.fork (leaf 0xf61dc39833) (leaf 0x123816))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1e638c698b3)) (.fork (leaf 0x15629c51883) (leaf 0x140850)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x15deb4294)) (leaf 0x1822c457831)) (.fork (leaf 0x1ba1742a81d) (leaf 0xbe15c0f817))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1b235c6a859)) (.fork (leaf 0x19226444809) (leaf 0xfadee25c)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0xe21bc3582f) (leaf 0xc4581300))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1e23bc758e7)) (.fork (leaf 0x17e27c4781f) (leaf 0x12c651278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x181efc2a8)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1aa2d44c895) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1a233c66891)) (.fork (leaf 0xea1942a835) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1d22c454889) (leaf 0x144681286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 45 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(forced h 2 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 16 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(inc h 49 5 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(inc h 59 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1566a5290)) (leaf 0x1de2fc5782f)) (.fork (leaf 0xf616c2984b) (leaf 0x14620c11803))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1be35c69857)) (.fork (leaf 0x2022043e879) (leaf 0x12c828)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x19a32462845)) (.fork (leaf 0xf61ac3182b) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xd214424809) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x125643274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1518f2)) (leaf 0x1722dc4c839)) (.fork (leaf 0xea1a432863) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1d639c718c3)) (.fork (leaf 0x1a22c448889) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1de33c6584f)) (.fork (leaf 0xf21d439865) (leaf 0x12589a))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x16e2a4538a3) (leaf 0x13e675282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x14c868)) (leaf 0x1e62d459893)) (.fork (leaf 0xfe17c2b84f) (leaf 0xee19c1b827))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1c23746a8cd)) (.fork (leaf 0x19a2b44e88d) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1d6334658c3)) (.fork (leaf 0x1de1bc2782f) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xc214427849) (leaf 0x114a27)) (.fork (leaf 0x1822844f891) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x2b5)) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x1ce1bc33863) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0xca12422843) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1b22644b889) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ae35469893)) (.fork (leaf 0xee19c2b837) (leaf 0x1288a0))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1762bc5582b) (leaf 0x14968b288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(inc h 47 4 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩,⟨(up h 45 [41, 37, 61] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 98 [100, 102, 34] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(pinD h 56 1 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(start h 2 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x149e8c516)) (leaf 0x1d62ec558a3)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x3f47d0f41d83705e07c))) (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1e635469853)) (.fork (leaf 0x106a0b) (leaf 0xe65c5388)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x2bb)) (leaf 0x17e2ec5789f)) (.fork (leaf 0xce18c23827) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1b22644a889) (leaf 0x11762744c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x164ec2298)) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0xfe17c2b81f) (leaf 0xde1ac1782b))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1ba3546689d)) (.fork (leaf 0x13e2444788b) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1d633c658c3)) (.fork (leaf 0x10a16f) (leaf 0xcd593242))) (.fork (.fork (leaf 0xc214427811) (leaf 0x2023c4778b1)) (.fork (leaf 0x1c22844e899) (leaf 0x134e6227c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x157ea8290)) (leaf 0x3b85f0b015e2a84702e)) (.fork (leaf 0xf616c2581b) (leaf 0x1322240c809))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1ee35c69857)) (.fork (leaf 0x2022043c841) (leaf 0xf45e1258)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3883906a0c818a30842044)) (.fork (leaf 0x1d61ac3182b) (leaf 0x11d80a))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x14227c4d897) (leaf 0x125e44486))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1776e72a2)) (leaf 0x17e2f45d8ab)) (.fork (leaf 0x1ca1a432863) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1e639c718c3)) (.fork (leaf 0x1a625449883) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x19e31c4784f)) (.fork (leaf 0xfa1d439865) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x13f6774ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(prev h 43 7 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 15 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(start h 5 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(inc h 51 5 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(inc h 47 7 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(up h 45 [37, 61, 13] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 33 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(inc h 56 7 (by decide))⟩,(up h 93 [94, 95, 85] (by decide))⟩,⟨(up h 50 [49, 52, 114] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x14fe9828c)) (leaf 0x17e2c4578a7)) (.fork (leaf 0xc21642a819) (leaf 0x5702e))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1021f43d875) (leaf 0xecdd2254)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1c631461883)) (.fork (leaf 0x1d21a432849) (leaf 0xb5563234))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1da3ac6586b)) (.fork (leaf 0x13a26c4a81d) (leaf 0x11ee36270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x16c6d129c)) (leaf 0x16e2cc53837)) (.fork (leaf 0xd619431823) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x2023846f8a1)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xf61cc31853) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x1e634c59873)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x13a66d280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x15e6b5568)) (leaf 0x1e22c457831)) (.fork (leaf 0x10815d) (leaf 0x4207c0e81b))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1c23646b859)) (.fork (leaf 0x13623445883) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1a232463889)) (.fork (leaf 0xfe1bc35867) (leaf 0x11f88e))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x12de54278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x184f022aa)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1d239c638a7)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1e2344678c9)) (.fork (leaf 0xf21dc39857) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1762bc568ab) (leaf 0x145683286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 45 5 (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(filled h 22 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 17 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(inc h 53 6 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(prev h 49 6 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨(bitC h 45 0 3 (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(inc h 60 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x14ce92522)) (leaf 0x3b05e0ad1542904602c)) (.fork (leaf 0xc21642b819) (leaf 0x2023c470881))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1aa34c62855)) (.fork (leaf 0xfa1ec3985b) (leaf 0x1298a2)))) (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1141bf)) (.fork (leaf 0xd219c32829) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1f23a473869)) (.fork (leaf 0x1762744d88b) (leaf 0x11ae2e26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1686c9590)) (leaf 0x16a2cc4a835)) (.fork (leaf 0x1021842c821) (leaf 0x20230440841))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1be35c6789f)) (.fork (leaf 0x13e23c4580f) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1da344668c5)) (.fork (leaf 0xf61dc3a873) (leaf 0xd159b244))) (.fork (.fork (leaf 0xae15429813) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1151a1) (leaf 0x1376674cc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x15b6af292)) (leaf 0x1622bc56831)) (.fork (leaf 0xc21742d855) (leaf 0x7a0d40e815))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x18628c41803) (leaf 0xf85e925a)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ae33c638c3)) (.fork (leaf 0xda1ac3282d) (leaf 0x11e88c))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1be2844f81f) (leaf 0x129e4c276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x17def42a6)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xea1a432845) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1aa2744a893) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xf21d432835) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x3e83f07c0f51c83505a074)) (.fork (leaf 0x15229c52889) (leaf 0x14267d284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(prev h 44 6 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 16 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(bitC h 30 1 3 (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(prev h 52 5 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(bitC h 15 1 4 (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(inc h 48 7 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(inc h 58 6 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(low h 122 [124, 126, 114, 106, 90, 58] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x153ea028e)) (leaf 0x17e2bc5388f)) (.fork (leaf 0xf617c2e85b) (leaf 0x640a813024043084))) (.fork (.fork (leaf 0x104131) (leaf 0x1be3646b897)) (.fork (leaf 0x1021fc3b86f) (leaf 0xf05d9256)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ca334628c3)) (.fork (leaf 0x1d61bc35863) (leaf 0xb956b236))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1d638c6586b)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x122e3e272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1508f0)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xe619c31823) (leaf 0xd219c32863))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1d6394718c3)) (.fork (leaf 0x1a224447889) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1a233c4784f)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x141852)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1616bb574)) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0xbe16c2b81f) (leaf 0xda19416825))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1f23646a8c9)) (.fork (leaf 0x19a2744688b) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xfe1bc3382f) (leaf 0x120890))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1822844f89d) (leaf 0x13e84c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1578fe)) (leaf 0x1fa2f45a89d)) (.fork (leaf 0x1ce1dc34867) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1ae27c4b893) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1e234466891)) (.fork (leaf 0xee1cc2b837) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1d62b45588b) (leaf 0x147e88288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(inc h 46 6 (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩,⟨(up h 45 [46, 47, 61] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(bitC h 23 0 1 (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(prev h 50 5 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x14be9051e)) (leaf 0x1da2b4558a5)) (.fork (leaf 0xf21642b855) (leaf 0x2023fc6f8bf))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x3a43c86d0d61a834c49052)) (.fork (leaf 0x1021e43a859) (leaf 0xe75c738c)))) (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x17e2ec4f83f)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x107145) (leaf 0x1e23a4738c9)) (.fork (leaf 0x13e2744d88b) (leaf 0x118e2a26c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x165ec4298)) (leaf 0x1e62ec598a3)) (.fork (leaf 0x1021842f85d) (leaf 0xea1cc1a833))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x19e27c4888f) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1a23346588d)) (.fork (leaf 0x1021c437831) (leaf 0xcf597242))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x14227448821) (leaf 0x13666527e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x159eac292)) (leaf 0x1622bc568a9)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x13a2340e80d))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1be35c4b857)) (.fork (leaf 0x14622c41803) (leaf 0x12d82a)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1ce324638c3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1be2844f88f) (leaf 0x13b8c6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x17a6ed2a4)) (leaf 0x17e2ec5989b)) (.fork (leaf 0x1ca19431845) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1da39471865)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xea1cc32835) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xea1742a815) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1ce2bc53827) (leaf 0x14167b284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(prev h 44 4 (by decide))⟩,(up h 86 [85, 82, 118] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 105 [106, 107, 109, 121, 73, 41] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 15 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(inc h 51 7 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(inc h 48 4 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(inc h 57 6 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1478de)) (leaf 0x1622bc4782f)) (.fork (leaf 0xf21642a819) (leaf 0x79072))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1021f43683d) (leaf 0xee5d53a8)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1c634c61883)) (.fork (leaf 0x1d61ec3686b) (leaf 0x11b806))) (.fork (.fork (leaf 0x109147) (leaf 0x1de3ac658ab)) (.fork (leaf 0x17a2844e88d) (leaf 0x1398c2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x16f6d729e)) (leaf 0x16e29c4b837)) (.fork (leaf 0xe61ac33863) (leaf 0xee1cc2b853))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1e639c728e3)) (.fork (leaf 0x11318f) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1a233c6388f)) (.fork (leaf 0x1e61ec39833) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13b66f280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1606b9296)) (leaf 0x1622b448831)) (.fork (leaf 0xc217c2b84f) (leaf 0x13e26c0f81b))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1f23646b859)) (.fork (leaf 0x13a2444688b) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1b232462889)) (.fork (leaf 0xfe1bc3582f) (leaf 0xc758730c))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x12fe5827a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1568fc)) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xde1a433847) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1ae2644b893) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1e2344668c9)) (.fork (leaf 0xfe1dc39857) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1d62b4558a3) (leaf 0x146685286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(filled h 56 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(prev h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(inc h 54 5 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(inc h 50 3 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1468dc)) (leaf 0x2f0580ad1542904602c)) (.fork (leaf 0xf21642b819) (leaf 0x7))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1aa3144a855)) (.fork (leaf 0xfe1ec3585b) (leaf 0xeadce252)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x2023045e8b1)) (.fork (leaf 0x1d21c434865) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1422744d895) (leaf 0x138840))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1696cb594)) (leaf 0x1ea2f45a835)) (.fork (leaf 0xce19431843) (leaf 0xee19c2b847))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x3bc3f8700df1b43584f05e)) (.fork (leaf 0x19e27c4780f) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1da374668c5)) (.fork (leaf 0xf61dc39863) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1c629451883) (leaf 0x1386694d0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x15d6b3564)) (leaf 0x1822c457891)) (.fork (leaf 0xfa1742d81d) (leaf 0x7e0dc0f817))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1b235c6a899)) (.fork (leaf 0x15226444809) (leaf 0x12e8ac)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ce33c63847)) (.fork (leaf 0xe21bc3584f) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x12be50278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1816fb2a8)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x17e0fc1b82f) (leaf 0x1d239c718c7)) (.fork (leaf 0x1aa2744c895) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1e2344678cd)) (.fork (leaf 0xfa1d42a835) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1d22a452889) (leaf 0x1438d6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(pinD h 45 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(forced h 2 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 16 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(prev h 52 7 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 111 [112, 109, 107, 127, 79, 47] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(prev h 49 4 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(inc h 59 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 95] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x155ea4290)) (leaf 0x17e2bc4782f)) (.fork (leaf 0xf617c2d81b) (leaf 0x12620c09803))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1be35c698c7)) (.fork (leaf 0x2022043f841) (leaf 0xf25dd256)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ca334648c5)) (.fork (leaf 0x1d61bc3582b) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xb214424809) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x124e42274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x151872)) (leaf 0x1722dc54839)) (.fork (leaf 0xda1a432863) (leaf 0x2023c440871))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1a228448889) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1de33c6588f)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x12581a))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x15e2a4538a3) (leaf 0x13de744e6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1626bd578)) (leaf 0x1e62d4598a3)) (.fork (leaf 0xfe17c2d81f) (leaf 0xde19c17827))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1b23544c859)) (.fork (leaf 0x19a2b44888d) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x19e3346584b)) (.fork (leaf 0xfe1bc2782f) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1de39c5786f)) (.fork (leaf 0x1c22844f899) (leaf 0x133e6027c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x2b3)) (leaf 0x1822fc5d89f)) (.fork (leaf 0xde19c31847) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1422644b889) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xfe1dc2b837) (leaf 0x128820))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1d62ec578ab) (leaf 0x148e8a512)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 47 3 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨(up h 45 [47, 61, 13] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 18 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(prev h 50 7 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(start h 1 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x14b68f28a)) (leaf 0x1d62ec5582b)) (.fork (leaf 0xc21642b855) (leaf 0x2023fc7b8bf))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1e635c69893)) (.fork (leaf 0x1021e43b869) (leaf 0xe6dc638a)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x2bf)) (leaf 0x17e2ec5783f)) (.fork (leaf 0x1ce1bc33847) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x102145) (leaf 0x1d239c728a9)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x117e2844e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1656c3298)) (leaf 0x1e62dc598a3)) (.fork (leaf 0xfe17c2781f) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1fa3746689d)) (.fork (leaf 0x19e2444788b) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1d633c6584b)) (.fork (leaf 0x1021c437869) (leaf 0xce595242))) (.fork (.fork (leaf 0xe214427811) (leaf 0x2023c4768b1)) (.fork (leaf 0x1822844e891) (leaf 0x13f84e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1498e2)) (leaf 0x3b85f0b015e2a85302e)) (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x19222424809))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1be35c63857)) (.fork (leaf 0x20220430841) (leaf 0xf55e3258)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1151c5)) (.fork (leaf 0x1d61ec3582b) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1e23b4758e5)) (.fork (leaf 0x17e2844f897) (leaf 0x126e46274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x152874)) (leaf 0x17a2ec5589b)) (.fork (leaf 0xea19431845) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1a626c49883) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1de33c4784f)) (.fork (leaf 0xfa1d439835) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xba15422815) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1428d4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 44 3 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(prev h 15 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(start h 7 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 29 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(inc h 51 6 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(pinD h 48 1 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(bitC h 33 1 4 (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x150e9a28c)) (leaf 0x1de2fc588af)) (.fork (leaf 0xf21642a849) (leaf 0x6704e))) (.fork (.fork (leaf 0x820c416811) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1021f43d85d) (leaf 0xeddd4254)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1a632c61883)) (.fork (leaf 0x1d61bc3686b) (leaf 0xb6565234))) (.fork (.fork (leaf 0x101147) (leaf 0x1de3ac718cb)) (.fork (leaf 0x17a2844e895) (leaf 0x11fe38270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x14f86e)) (leaf 0x17e2dc53837)) (.fork (leaf 0xe619431843) (leaf 0xba16c2a853))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x11018f) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1e61ec39863) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x16a2a4528a3) (leaf 0x13ae6e280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x15eeb656a)) (leaf 0x1622b454831)) (.fork (leaf 0xc217c2d84f) (leaf 0x13a26c0e81b))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1b235c64859)) (.fork (leaf 0x19626c45883) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1d232463889)) (.fork (leaf 0xde1ac3382f) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x1de3ac738af)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13d8ca))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x185703604)) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xde1a433863) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1ce38c53867)) (.fork (leaf 0x13e2644b893) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1a233c48851)) (.fork (leaf 0xf21dc2b837) (leaf 0x12789e))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1d62bc568ab) (leaf 0x145e84286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(inc h 45 7 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(filled h 38 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 17 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(pinD h 54 0 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(prev h 49 7 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(prev h 60 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x14d693524)) (leaf 0x3b0580ad1542904602c)) (.fork (leaf 0xf21642b849) (leaf 0x5))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1ea3746a855)) (.fork (leaf 0xfe1ec3986b) (leaf 0xe9dcc252)))) (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x2023045f8b1)) (.fork (leaf 0xe21a433829) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1d239c54869)) (.fork (leaf 0x17627c4d893) (leaf 0x11be3026e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x168eca592)) (leaf 0x17a2e45a8a5)) (.fork (leaf 0xd619c32863) (leaf 0xbe15c27847))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1fe37c6789f)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1da374688cd)) (.fork (leaf 0xf61d439863) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x15629451883) (leaf 0x137e684ce)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x15ceb2294)) (leaf 0x1e22c4578a9)) (.fork (leaf 0xfa1742d855) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x15224444809) (leaf 0xf95eb25a)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ce35c638c3)) (.fork (leaf 0xe21b43282d) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x17e27c4b88f) (leaf 0x13c848))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x154878)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x1ca1b432845) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ea39452865)) (.fork (leaf 0x1aa25449815) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1a233c668c9)) (.fork (leaf 0xfa1d432855) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1161f5)) (.fork (leaf 0x1d22a453889) (leaf 0x142e7e284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(prev h 44 7 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(forced h 1 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 16 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(prev h 52 6 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(inc h 49 3 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(pinD h 59 0 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(bitC h 57 1 4 (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x148860)) (leaf 0x15e29c4782f)) (.fork (leaf 0xf61742d81b) (leaf 0x7f0fc1f03c0700c0))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1ee3646b857)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xf15db256)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ca354628c3)) (.fork (leaf 0x1d61ec3786b) (leaf 0xba56d236))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1d632c5586b)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13a844))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1736df2a0)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xe61ac31823) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1e6394718c3)) (.fork (leaf 0x16224446889) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x19e32c6384f)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x1f23d4798b5)) (.fork (leaf 0x3483905a0a814a28842024) (leaf 0x13d673282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x161ebc576)) (leaf 0x1762d459893)) (.fork (leaf 0xfe17c2d84f) (leaf 0xea1941a825))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1f23646a899)) (.fork (leaf 0x15a2744888d) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1d633c668cb)) (.fork (leaf 0x1de1bc3384f) (leaf 0xca58d240))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1de39c678af)) (.fork (leaf 0x14227c4e821) (leaf 0x13365f27c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x18c7112ae)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1ce1a433827) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1a233448851)) (.fork (leaf 0xfe1dc33857) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1d62bc558a3) (leaf 0x148689510)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨(up h 45 [46, 61, 13] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 18 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(inc h 55 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 82 [81, 84, 90, 66, 114, 18] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(prev h 50 6 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(inc h 62 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x14c691520)) (leaf 0x17a2b45288d)) (.fork (leaf 0x1b21642b855) (leaf 0x2023fc70881))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1111d3)) (.fork (leaf 0x1021e434839) (leaf 0xe7dc838e)))) (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0xf21a433865) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1f23a4738c9)) (.fork (leaf 0x13e2744d81b) (leaf 0x1378be))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x14d86a)) (leaf 0x1722d459835)) (.fork (leaf 0x1021842e821) (leaf 0x1722d41c835))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1c237c6789f)) (.fork (leaf 0x15e27c4788b) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x19a32c6288d)) (.fork (leaf 0x1021c434851) (leaf 0x122894))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x1c22844e821) (leaf 0x136e664ca)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x15a6ad292)) (leaf 0x1622bc56891)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xbe13c0f80f))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1ae31c4b857)) (.fork (leaf 0x14624c41803) (leaf 0xf75e725a)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ce33c648c7)) (.fork (leaf 0xe21b43582d) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1be2fc5089f) (leaf 0x128e4a276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x153876)) (leaf 0x1762cc5589b)) (.fork (leaf 0xda1a432845) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x17a1f41e835) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1aa2644a893) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xea1cc2a835) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1111a7) (leaf 0x141e7c284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(prev h 44 5 (by decide))⟩,(up h 86 [82, 94, 70] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(bitC h 40 1 2 (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 90 [89, 92, 26] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(inc h 48 5 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 30 [26, 62, 94] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x152e9e28e)) (leaf 0x17e2bc5588f)) (.fork (leaf 0x1b21642a819) (leaf 0x610a212422843084))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1b235c698c7)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x12b826)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x19a324628c3)) (.fork (leaf 0x1d61b43582b) (leaf 0xb8569236))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1de3ac5586b)) (.fork (leaf 0x17a2744a81d) (leaf 0x121e3c272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1706d929e)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xd619c31823) (leaf 0x1b235c2c857))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1ce394718a3)) (.fork (leaf 0x14224447889) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1de3446788f)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x124898))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13be70280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x160eba572)) (leaf 0x16e2d4598a3)) (.fork (leaf 0xbe16c2b84f) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1c23646a899)) (.fork (leaf 0x19a2444688b) (leaf 0x12f8ae)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1d234464889)) (.fork (leaf 0x1de1bc3584f) (leaf 0xc8589310))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1de3ac678af)) (.fork (leaf 0x14227c4e899) (leaf 0x130e5a27a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x188f0a2ac)) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x1ce1bc34867) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1ee39c63867)) (.fork (leaf 0x1ae27c4c897) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0xde0bc15827) (leaf 0x1c234466891)) (.fork (leaf 0xee1cc33857) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1d62ec568ab) (leaf 0x144858)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(inc h 46 4 (by decide))⟩,(up h 87 [85, 95, 71] (by decide))⟩,⟨(up h 44 [42, 12, 108] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 18 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(inc h 54 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(prev h 50 4 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 22 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(inc h 61 7 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 55] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x14f69728c)) (leaf 0x1622bc558a7)) (.fork (leaf 0x1b21642b819) (leaf 0x4f01e))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x102a03) (leaf 0x12a824)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xf21a432829) (leaf 0xb4561234))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1de3b47586b)) (.fork (leaf 0x17a2744d895) (leaf 0x11de34270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x14e8ec)) (leaf 0x1ea2d44a835)) (.fork (leaf 0xe61ac32863) (leaf 0xde1ac2784b))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1141df)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1e61ec3b873) (leaf 0x123896))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1e638c69873)) (.fork (leaf 0x16629c51883) (leaf 0x1408d0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x15deb4566)) (leaf 0x1e22c457891)) (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0x13e25c0f817))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1922a444809) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1111c7)) (.fork (leaf 0xe21bc3382f) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x12ce52278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x15587a)) (leaf 0x1822f45d8b5)) (.fork (leaf 0x390360680ca18822024) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1aa2d44e895) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1a233c66851)) (.fork (leaf 0x1ea1d432855) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x1f23dc738d7)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x144e82286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 45 4 (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(filled h 14 (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 17 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(prev h 49 5 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(bitC h 34 1 2 (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x156ea6290)) (leaf 0x1de2bc4782f)) (.fork (leaf 0xb614c2581b) (leaf 0x18620c21803))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1ae34c63897)) (.fork (leaf 0x2022043e841) (leaf 0x12c8a8)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ca354668c5)) (.fork (leaf 0x1d61ec35863) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xd216424809) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x125643484))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x176ee62a2)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xd219431845) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1d639c718a3)) (.fork (leaf 0x340580a012223846010) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x19e32c4784f)) (.fork (leaf 0xf21d439855) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xb215422815) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x13ee76282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x14c8e8)) (leaf 0x1762dc598a3)) (.fork (leaf 0xbe15c2781f) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1c23746689d)) (.fork (leaf 0x19a2744680d) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1d63346588b)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0x121812))) (.fork (.fork (leaf 0xe214427849) (leaf 0x2023c4778ed)) (.fork (leaf 0x1c22844f891) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x2b7)) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xee19c31827) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0xca15422843) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1422644a889) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1e6354698c3)) (.fork (leaf 0x1ee1dc33857) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x110a1f)) (.fork (leaf 0x1d62bc5588b) (leaf 0x14968b514)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(inc h 47 5 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(pinD h 19 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(inc h 56 6 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(start h 3 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xfc614f8c7d05350fbe4e78c2684eb30a4510827514490fa61cd839705150e7e1d0839f05150f9e87c910885e30bc479a43e585e23cca1f0c2f11e610f7e1788f2e87bb0bc479642db85b639221edc2db1c8d0f0e16d8e44877f0b6c72143bd85b63902170c2e11c750eee1708e3887730b8471b43b385c238d21cac2e11c650b961728e1c86db0b9470d436b85ca38621b4c2e51c2d0d961728e1486c7002c706436185e636da1afc2f31b690d761798db286b30bcc6d8435783963652176c2ed1b090d561768d8285df0bbc6bb42f785de35d2171cd6705ee0b8c6ac435385ee3552192cc1b0649064e60d8192814b305c052406598360192031cc1b00c50d065f3833f92b22bca19ecc1f017611fc096433b940611cc2224339909233344234337874e0a2a19ac7c1108d0cce613856506630c841b7432f90961ec440c432d92762c144b9432b8262307a191cf491e960bd64ad8323184d0bc679480011e5500b660f812d005a04ca175cac715920a32174cd8d1b1e028e37080a318510b9670882b11c250b867178e310f950b7e70f8c751c410b6e71e82b71c7d0b4e38a8c24824337f46fd8c6d1ba104766f2811d1bcd002e0058df71bca379c0e6800b05ce0bcc6fb81211b4e36dc6e4800b05e6072c6fb81211bf237746ef8dd11b8a36d41958da4839b36ec6358dbc8243379c6f28d9d18be367a005c32d02420bcc6dc82e71b560bc46cd82ed1b16073416d82df05c20b94169800b220e441468d400b801634a2169c2d31a6d0b961748d4085c30b946a742df85c2357a16dc2db1add07361758d7c82430bcc17381cb05da0bbc6e68dcf1b7636f46db8da71b5236746cf8d971b0a35dc09082e305be355c6ac8d531a8e07346a241219ace35846b1812105e90cb617982e7039637846f18dd1061637246db8da9065736546c68c571b1d0c2e6e88dbb18ce36f217bc2f71a860a4c6a242f785be351a17ac755183d0bce6d682b31b5d0b9e0e582f11b31072e17982f505ce0b8c16f8d691ad6358c6ab8d591aa6351c0e58d4485eb0bbc6bc42f385da361a178c2f105de0bac6bd42f185da3622177cd71000635ca176cd7f05423602175c2db05ce35b216dc2e105b63572170c2e505c23532172c2e905ca34fa174c2e905d644148818d1885d7002c69342e985a634d2173c2db05c6356a16dc2e105b6352a170c2e505c234f2172c2e505ce440c8808d1685cf002c69242e585a634ca171c2db05be352216dc2e105b634ea170c2e105c6440487f8d1485c7002c69142e185a634c216fc2db1a720b7c17090fd21f63442170c00b1a3d0b7e1698d2c85b70b6c16f90ff21fa344a16fc00b1a410b6e69782d3983634aa005cc171a3900260048cc100150b3e0048cbf00150b360048cbd00150b0e0048cbb00150b060048cb10015001e0048c93001500160028c47000d0ade0028c45000d0ace0028c43000d000e0028c41000d00060008c3f00050ac60008c3d00050a860008c3b00050a4e0008c3900050a4660e8c1918650a3e60d8c1718610a3660c8c1d185d0a2e60b8c1b18590a1e5c3800a850b2a9400542839546002a13dc971000d09e64b7800684ef25b4003427592d6001a139c969000d09b64b3800684d72594003425992c6001a12bc961000d0956495800284a724a4001424d924e000a125c9250005088648d800a843f1f74003421d8fb2001a10cc7d7000d08563ea800684271e7c00142118f36000a101c79900050806382800683ff1c0400341fd8dfe001a0fdc6fd000d07e637d800683ef1be400341f58d92000a0f9c6c7000507c6360800283df1af400341ed8d76001a0f4c6b9000d07863598006839f199c00141cd8cc6000a0e5c66100050726003865f00090716003865d0009070e003865b000906f60038659000906ce0038657000906a600386550009069e00186530001069600186510001068e001864f00010686001864d0001067e001864b0001067600186490001066e00486470015066600486450015065e004864300150646004863f001505fe004863b0015059e31a800882cb18b400441638c4600220b0c60b0011057e304800882bb181c004415b8c0a00220acc58f0011055e2c5800882a7161c0044151891e0022094c48d0011049e2458008824b0cfc002410d867a001207ec33b000903e619c800481ef0cdc00240f5866a0012078c333000903be198800481db0cbc00240eb865a0012073c2f100010396177800081a30bb400040cf85d60002066c2e30011032e0d480048193069c00240c7834a0012062c1a30009030e0ce80048183066c00240bf83320012056c197000902a60b28000813b0344002408f819e0012045c0cd000902260658004810f03240024085818e0012041c0c5000901fe061800480fb0304002407b817e001203cc08b000101de044800080eb0214000407381060002038c07f000901be03e800480db01ec002406180f2001202ec077000900de03a8004806701cc002402f80e20012016c06f000900ae0368004805300b40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x3b447698ec519223af237ccf9d13be3e7a37bca71186d1bd62228c65089d1bc648188d08adf15bc5bc8c268ddb0ebc2dd46bb885a1aec148457f977a2edc61b4375871a112a1b1cb6f0ca22ce21afc45308ce113a1abc56d0362152a185cc25120d0bce2bf8c2a85cf1f2442042e596ce10ea170c03903a90b7e2148a5d18510b6e1ba8c2683970a4c334411d8816101c61a411b9f3a0e2c7cf400b85be1bb416d82e105da38b4172835f06ae002c0e582e705e638346fd8e0f1b760c2c08d8dbd1bfa1c6c6c7411b9b2a36a408e8dbd1b7637f46fd8d9d1b3e046c3a18c1e823b36dc6d28db51b96377408e8df286af0d5c6e28363024237621afc36302420d7c6ee8df50016383a376ce4d1cad0b7e7358e690dda396416f8e5a8ddb0bb471483bb07b60db67268e5485db0db4376835d1bea0bb41af8dde8ddb382c1ae8def1bca379c7048dfd18de37ea1aec2ed1bb6376418582ef85c63702176c2e306ae371a171c35d0dda1bc417682ef0dd60b8a378c2e91b251bb63688da28dd71bac60f8d630d323582375cd6100be358a003cf1b000e3c72374cf57000a3d62372cf650dca3d941a58f668dcb309c4bd8f668dc71b8c60f902b090a40a2371d029090240aa2e6d09d16a6427a281c5032192173486345038a0630aa370d0e9059e43aa1b0d0f1001243ca1afc3571b960d8436882e71b4d0d5e1af86e105d20d5a370c6d11b491b5e24b84748da3367405e8d9e8d9b37ec6fe878b0f0a0a42364cf971f563eb47ce8f9f1f22328c7c3403f8cfe305c01f46c781320232362c6710e6d1b0e159828e8d8330ac5e0887317591af618c834505f11aee49c89a88d732a0453e8c368d6f2c5457e46b5a0fa146c83f46b398521b7453d86ac8d6310ec14646af908608540f782908d5b30a43558d03144d1aae50f8c28842b210410a88428d4b17f435286a98c861a9e059828e8d4b061c32246a39fde3fc42078a7918511a8611681d28d3f30ac5d28d0317590cde1d183368d3b01ec03f825e8b6b16d4615469b98562f9c55d8ba481df0fe407783fe8d272acc55a828c8d072054610466d984e11fc333c05706dd199660f876503f2198e3b882908cc308dc11c828a8cbf2efc5558bae8cbb23b41648c208cb731641314659984206c46108175040e076a32bc2a502ea099232ac18d0529194e11c808c8ca3260c4c2828c8c9f036460f464d8aa6128426d45118a22144c14744b7896e12d4145464b93da27dc14841f9983e1d940fc87608c93288461446478b92127c2dd4645854a0a72321c29505360304320c2a7051d18fe83e8b0920fd18f653a8a7b052118ee12f8c5304c518e60bb84ca8c6b144c0bb84e08ae70e442b9405f80be1a746134317862e10641fd44fd8be613f2319c6d30e6d18c605f828e8263309444588d2806b00d461081310c1d188e867860121a1183e61288e90c4504c60138025006e183c09a8c1f18b604c2281d0c72192140c5e28c288beb15942fa462d908e3324422462b984a23fc44188d68c5323a4469460f806a308430788e91849183e30786228c4f29b453382908c4b25f45638b3a8c473094386861792062352308cb0f186d183e2398c1e8c1b2afc55e828c8c1725f44d04609885a268a303c373184d18167438e9c8bff3b441558ed28bef1dcc3ba85848beb0c841bd45ed99961daa09ac135183d17ae5148c2883e307c4101828c8bd3127c25845e392b22ddc26145838932160a26bcbdd09ad177e2e982628baf148461a45d595ee33dc57d45c58f5a1e8a2dfc7c515e50b0e85882c32165103e7f7840f1fe116f683e907f162a2c5c14845ab826e307a2d4c3910b65169e1c885b48b4b307c62d81308b472ed45d745a18892329c222459d9f823f5a2cdd037058240e22cccb6f1689162686985888b2f172c2d94591874a11122c7c49f0b610ca62c083288b1b309c2b683728b17282422242cd859a43722c4c2cd21b50f5e1eb8c2889032a642408c268b0f1f1421f458597c22f6461b45838b9216e22bfc5b9191616ba2bec8e90e1a1ce22bdcc2111d208722bccbe11212303210ecc21102a0874409457795ea343c57c45738b9216ca2b8ca89088d15862e7855f847616d22aec8750f450f5e1ea8c9507ad145e4268851186d142683e851520fd141e61088251029140e86385df219113fe4e98ccd13a113f611d85ba89f7268467d899e89f329a461b42cda1ae0b3486c44ef911a222c14644eb88662e92267ca07099d139e4ed8b551345135e5f28c3689ab32a422341f383e60a32268cabb0681133e502828c899b27644ed8c368997137c64a84e0896330ac11d84b0898b063c2b382048987309c4e58cfb139112fe5418a89185212ee1c6844c8973309446c44b18b9616da252c9771679124e613837719320dca1bbc377184d12461668610891f11e4613448d893e12941a08c2a88fb3084474847c891716cc61544879262268223ecc210cfa2d44409447589b6138c0628511051d110e610867b109e206a21fc2b110f61eac3d1443b8f8a210221cc40d08120a3a21ac9cd19ee2742219cac3158a0a32216c9dd13ae0a42215cbe71855109e24c85ba884b295c21243af875e0ec4145442594b60a42210c7c5158a1e8a20ec84919b6210a20ac13b027a0a3a1f9c5f30b5d0eb64fc89fd05190eae1d683ab0515) (ReplayFast.packedGroup 6 0x1a62c08068808f160402343098c060c22053c603014d08ce3108232860f187c18340418c3e0102171c2e30ffd0bde1718deb05ee1b84701439585c60e542e68dec85870b0c28147fb8ff6140a434d0792119219e83d908a90cb41e48454831a0a6419a417d05320c920b680a83e490573fac80148259fda4002410cfeb2001207e7e08fd890373f0c7ec48199f323eba40bcf9b1f5d20567cd8fb090270f0c7c142f19dee0bc2408cef905e1202e7678ee290133b3477148079d9e3b92402cea51d71200e7538eba8017002c74a480180163a4a3ffcdeb07290b8e3ff82e31b851ffe6df8dd686c343841b043dba1be0d821ddd0e121c90db686f90e481b7036c73e435381b639ea005c0db001639fa176c3531cc5036e3ff836d07b60eec06d82ed1c551ffe1a98e668ffb0d4c7324361a1c60d82166d0d50599140e86185028e5b42fc39642c3a1360b0a3fdd09905851b4684b86d08dc7425436843e5a04e0f921f0d02507c1166e811859b0dc640c22cdc59b207d1fe67db87f79f421bf67c586e986463dd21e1cf4707850efe7a283be87733d041dc46e59e7a0eca191c0070dca1ba479d83231e991ba63748f5a8dcb1b947b442f19e160bc21b4cf0906d10d66782835887bb3c041aa40078fea0f740038eff0dfa3c42003c0071e3d1fd677487f39daa1fc675f87ef9d561fb674d86f79d0a1bae73883bd86ca39721cace0105ed0d9637086eb077a0e547118dff06c91bae7268e4e8dc337a42e6cdbf1ba50ba66a982e887cf3544174436187ce0d8437090ee86c30d8487b43e787ce173437090ec8b9b0d8487a42c3858642bc2e690a485870b0c85c46d18da242b42e690a28da30b0c85b43e587ca1b8c81a43e58b36410a1f0c3e10dc640ca1f0c59b20810f7e1ef86e3205d0f7e2cd903c87870f0c1ef83231ea90f7e3748f6287871b947b843bf877e0f0c1918f5287871ba47b043bf8dca3dba1dcc3b9077e0c8c7a843bf8dd23d7a1dcc6e51ed90ece1d983b906463d3a1dcc6e91eb90ece3728f6a85e30bc41d986fd1e310ece0038f2686d30f941b486fd1e2d0da60038f2486b30f841ac86fd1e290d660038f2286ab0f7c1aa86fd1e250d560038f2086a70d4c1e180db1c4e0ee21a9ce4d1ca50bde17b83bf07660da471242f79c9a3942174c3590da20ba41aa82f706a61baa242cab90f5e21ec3cc44818902121460f448f930225dc24784448ca70a8405a865282d30ac40dc818902d11b3e7f78ff10d461bda35bc94f0d6d1b2e15086cf0d950b3e1678c028fd72d4425246bd80021af206ac2b1093a05c40b4408d8542035405a808c8cb70a940ba865b0cad15ce2b98c2a8fd30ac42e247e78542194a31cc5130c71197e32f8c2a8c8b060c32247e5858229bc55347e38542025c1c9808c8fc3002460646338e2218ca2f1c5e3184d123624b848c8af300242bc47df8c3a2cf2197c32f18410cb6002832c88430ac421047dd8562108231bc3ff1936100223bc569001211dc30d8636826f307c036802f026d16de39c8cd10e7d076607a810d09bd06ae15b8513030a081c0bb81aa83af30840eb8c7103b116ce61585b7195a16ca2d2c5a50269161e562858689ff13fc61347db91aa3092069c2b301a51f662db8c2a8b5f16bc61545b98b7230aa3ebc81b18410f461e88c288fab000449647d3800a25ca3e8c9c9184d18be167862e8f9f235c61247cd91a63092383c2b30e0d1f0e5138c288f7b288c61441938f96064a17cc00105f11ee65128c288d7f000c35f47b785822a9a21ac435184d1ed64e98c268f67272c61347a5939a309a3d1c2b102d10f4e1e98c2887ab0f5461443d987b230a224ac2c109291e86150808c80630a4c018479f856e06aa0eec1dd18411e760eb8c208103000c04041d383a630823cdc1d91841076e0ed8c208f330ac43d1437186e2309a3cbc81918411e564098c208f270b3c601437986f2309a3c8c36f184d1e365d48c2a8f0f2eb4615477f801230323becba518551dae46c8c248ed32ebc6154767975630aa3b2cba7185504be0978c1e825b04b460f45b18b6230aa3b1c767183d1d8615086ca8e531dac60f468191b630921b5c765183d0d7646a8c2485df234461241cd801218da01ec03d0d02308206dc36b01b638140908dfb1bfa381c3bb8de71bd637541778dbb05a636f206dc72906ba379c6f281cd06ba379439480db05de375c6df83590da20ba41aa82f70dd60d4c6a88c4b1aa507366e88dd5039a0bba06dcdbb01b636f2313cfef0c4e3fc210dcc2511a504c661288e90261085e1ff84390816101c10b821b186907560ea8c208ebf0d141a6828a8ebb30ac5f488830d3d1d6e07180e105151d6633e857c814b028c0524757983e0b5c02a812c8ea73a044298e828ea3128c14544c580e200cc26241338266307a334c29312f21a54334474d94de29dc61b4373984e0dbc1b9831300de0a3a3a3cb670e872d0467e8b388dd71bac6b2435d86ba37ba281c50321991cb628190ca8e530d746f842e985d23642368c6d11b411c9e0da81b7066d1c8605d82d705291c7e1308c7704c91c6e49f8a288e2b429c5b490a88e1305e406582628d8f0a841cd86c68dbb0acc36e8a7b0e0d1c1676888b91da51c0e7f78a5d1fe11c06016828e8dff21841168291000a0a3a37ecf0f06163c3237dcedf1dc2))) (q (ReplayFast.packedGroup 6 0x293e4a2904e9497251482849418e221c4c14645f9950e1e4a181c941060630a22b1c5f90ac611ec16e861b0399291e388871305d529160c687a294870a2c19b831f07f128fe47288dc947730942ae8903051a1c5c1774a31851e144418084dc80bb075402e81da8de31bc46124a2b8e16072a514cc29051a284c4988648944f1c2c4644a258bfe3b7a332cc1f037a1a243324a2388de1112510c0570515237648188dc943f25544ad4a1b8f7a33c43dc4a1393fe28041464a0f983e036409943d798520e3421c83d68837309c34b8b770fa1104e209841b186907866138b6f03c224621bac45906e9157e61585f30abd28366fe87771bf51c3e6dd870f1b790bde6148fc7081e0bda505c5fd031e0a5a478c8f10f29282617483e7077a18143a94a03813627de1538264931717744c549f3984a0d743b5871909dd27b67c48fad13d73e444f3cf731ef512ee22c84ba93cb3ea47b986ea93c70b343968589139d27864ba8979051927364bb8b3e89ab1354224480196962d0a005c3e71002278473689d3139a002a4f0c3530015274e4c18e58928b4114560904687cf387c0be8e2085d30ba433f83e6923f247c4a28c2893a3406c5449018939f439c1b049cd85da036a4e5c5650a9527263a98e5a938f308401c8553138b05ec0ea404d809a00d4018489f840e227a093c129024e0ffa4e1cbe915762ec2497c92f12961f52136c26d15f5270602b8775807200c23b9c7730eea30da4dfccd10bd526f660f82910d161992025c035009600c24a1c46f184e12042168943116526ee2b3854a92d72d2c4b549b9934e26a433f8b5303a924ee2378c2716de24ea4dacb51168926c64ac8afe925b0bfc3bd4273934609cc4d047bb851a1eec496477b86360be2136c26d15e51de63bd8779186d26be1a389ab88de1bd24cec0c9051d24f649e89a890970e0414747b18be216ea197cc2110961ec41978cc70fad1f865f187e09337212c1484991a10e4224284906920e1262e0508964931341c484145d18ba2124217bcfcf1fc63fe2171c639051d0486171812105ed261e7bd8f9093073a041078e8293033fbc20f8ff092e7308414788870076102248acc2713ba24524b8c5fd06420fe46578404925b0bac496421f8f822bec10f884692df307c4b6c0bb02590c166148941182e0c124b5cb5116a6257c61049699d02218474149679d523ac24b2c17b04b9258e2e585ba92c311cc09a80ef082918f6563895a84033fbc31e8ff083ff08040ff87b892bf05ec27047e196d61f824aecb511675256e49887d4929b0d241a1828a8f4b309c3d28cf507dd251e74088591d05251679b83031e71247e79b89411e71143e287891e9287309c2408473086a1a2c60f493d998e269a49dcc27090211cc3d28697183d24d63cc828c925b0a343d3879892573f9c7fe41e1837a06a40f086ae925311e460f48a580b2229218ec31d05f1249e0a98c34924b309c2168291129a1ed2491c459088d245648a8c26924311e437a42df85be0a3a48fc50d186924762258c9d088d246e7588ec4922b245467a8919984e1a345b783ee922f268c67889a4922b309c3468b6f0f49244e36a87608bc71a5c2f146758cea0a3233dc67b134607bc341466f8cde072a1b5c72919a60daa488c6790ee21cf2487cc1f0ede1bbc3b1490b8b9e16c2483c55306ad2406614893f17a2192247bc55b0a9523b647488dc91b71f2c57948d98bfa063c39048d781ba037c14548d5853231e414d48d3851a072a3cec247048a1fd2204cc210f3a31cc0ee43d998520c0420483d891a322f427748cf985617cc17948cd848608fc3fa48c98ce6072a463c65d0f9d23161528183114d230e0da828a917f1f443d282590d5d22f633a81ca9177127424d828a91730a2c33088b890d70e9c06e886a917305bc0d687a2916f2dbc59c44518eb6114245ac6db0ede1cea459c291085a253c3da48b1955a2abc14648af8be618043be48ad851619840b446e7960a2c1c14846cb8dce1b2a455c1b1184218a2454c30b0f9d229e14e8c61053d1d462508750914b00e406f81af0061228e18f82f88b07160c615489f82ee076a2b0c5611855226661585f30b5e225612382450515224e17f82f891230c2c177488f83121e8a444c1d318fe0752443c20704160a3a438c0a107a11146239845090df12a42e485ba90d702e404a87e68fff0b2431547f998562efc55887648fef1c5c3b0445d88ba2a1461447f5869e0d441454255956e2ae41464241848205bc12e424b84aa092c57947f39ffa3ffc2078fe31f8a3f3a3f8cc2511c61daa3f7d05920e51fb682c906c87bf412c80f83de8f5f3fd480446ff9f963f9237ecfcb1fbd1bde7d18fb88dd73ddc7c646e59eee3e4a1eec3dd0dc91ba676b8eea8dc33b5c77846219d5a3b0230fcead1d8d17162e28e9c86cb0d9473c46039cbe39e22e6c3651ce50ece72f8e7286ab0d543fc8fcc86ab0c8c3fb8fba8647001c37e8fa4800f001c3748f8e800f0c8c1aa83b3000e3cfa191c3231ef10d562e683550fea3c0a2e6c5cd0fe63bb22e6c5cd0fe23b622e6c5cd0fde3b0a2e6c5cd0fda3aba2e6c5c50dee3a7a2e2c3bd0dd63a221dec365077a39d21b2c39506ca39822c0c859044a1bfa2aecc2512061c644684503955e0ac43e287af0ab912261588ab911161712035c48900d5) (q (ReplayFast.packedGroup 6 0x270a5e7c3a90ef92f362f085c90f0d2f2e05d847307f12f263c486790e69247e77e82c91df5036e48f80db178e39da06dc0db1d1d2f1e7408e83190e39b25e2cfb507523eca534d07d14d241fa5dcc71311912ece47e897a975b1c3460f45958bc216543c344af846e12bc5224bab81420b1412e8ba99912096a0eecc21007a0b140ee4ba788aa30d2188c31105f1242e5b38b4b16890e7e615839f12152e960db80d68bd317a46154ba18e2e1c641464b9b984e016c23c8790963308341048c3496230a3c320809f00f72c4458c807b01a52e6660f847300592dee72d860318423a2c74689831cda0eca57bc3a90889153e2a788f6921b1a5c4864acd9ff23fec3818fdb0df929865b78b4489f3298427c4699804a0a2a02fc69900be307a53bc0a104b9243648682e6949f098c62c826490173b4415c8ed28fb330ac2e587d8900f202c4038ed11da63b246488ebc83fb1ce40fe87369497004400b8337063211bc1fc483185a61f32387cc1f1bca1c3c090482f8746288a380cc1f066e11cc077870087cb0f9441843b987ca20ba1acc35907710d4e1a98e8e923f036c7484831949620c22cdca4b20c50f0e2cd8ff5201d0efe1df891f07863e1247ac3bf1f01217e1df8f7e8b37166c52743e1a0260f8242dc40f1852080442f885b0d9d0b2616488f5184122ce2498a768bab22cc613436f8baa309c57d8af716f60bd41b74937834a24da489c1a3122528fe5b38abb1369287e3af828b0ea22b324e0c70d147d24b61a18397125921c661485dd10e11a0661289030d01227e44f8c208ccb06cc33240d781ae27024bac975143d2e5624d892c8c7b25f431e47f790ee1b543fb4b9398562efc5558ba68fcf0e4c05c80990fcd2e2e24d831f11252d7e1a28b5e944f25fc5134b2b80aa2caa534c52514d12a46250838f05fe1af250dca1b18511f8654887e0971321d43d587988c070f9c3014b87871e10125c2cc1f015e04ca5c1cbe70ed12e065a8827296ff24fc5a589a096fb2f0c3b34b7990f21d925b8c0590f212da612d817b18412d7e256877a96af40441f04b558d2e21025a6cb6704292d1e5a8867d13412cde4fd8c2a966b2aec6154a278d1e289a515c68f14552cc64278844965f2f3c3c9466b894e12a414541cb8cd6072a596cc1f0266313409a47fd8ffa20ba595c0d7035e1dd2594c385071230d2593c3bd0b8a18144c18e6c964b307c0998c4f0b5501ee03d807f04c12c8e7fc8b1f949e40342cd4b1d8042006432080af11a92c6e0a48777183d2c66044809d04c12c46042808b04c12c3e39d8cc30e79266e427899a961737f46fd8149141a307a577c08515dd0e267ce83891f3d24de34989370fa90e167cf8f9d070a2c2637c8c268f5f3e746518f9e8713277c1c48c2687bf1ebc1ef4b07983e11fc02d8134960b309447e876a960730941ae87cd061633b414d4b01a0e2415482e4aef8116097a3eccc2b0b6232ac3ec4aed957e2ce2575c97716a62d0a4bdcc2505de335c3b5433f96ca0cfa489c3ad12250d2e1a5897b184d0e767da839d1f652ba6610867d11ea1e52570c0fd051d021e12e808704c52b767628eda91e3308433e88f093db17740508266897716747df88211fa61ff47f384ba8d931b244f64adb8076082c0ef4641854a19022ddc3990b9e16ea56acc2b0be208ec2d946d78bba0c0436b4ad3872217cc3234ad1984e0b6c64b8606959b0c641c78892959712b44514ab98d2a19c40e546558bfa19522ebd07d20fe1ad42eb4a698a460a3c58a8a68956f292c8304aaf81760ff2553c117021e0972552c12d18c604ba1fec3ff192e0ff2551c1db00ba18c2550cc250c5129be5378c24953f016c2c64a9d95fa336c57b4a9b81760ffa54cc0510b492a3605d8c1e950f23a40b78c2094f3239436f873694ef181c1bb856f05ea2bca537c8e30f9929b643c8bc3176129ae0b9825c94d3000c14845eb985224dc5df85ea94cf255c3ea4299853a316c14c4a65858a0972531cb511689296618588fd14b10d065bb834094b302ec14a465d9842197452c4a5d80da00dc3cd4a5982de0172528c17d0f350cae05d812e849b0cac03e812c83e7294401680ef051d073e0e7824d03e5295e60f81330b4a02bc028851094ab2fa43be4a51983e04ec05881328a9b153447b49d195062a24614838d089d26fe7408e83044a08b4147494588fe248e05d83f88cc71dbc331413f827e050461a47e381721f8a2c7cc2b0b92163a45ec08b010a096a3d8c5cb0f610fa61f48922905b1c6434888bc87a3173c1e844bb9ffa20bc808886507c21c5452582cd20c2273c83a8589210e1b8c3964329856e0a42034c0690652018c008832486eb12ec6508374902729fc5438c36900b0c0c4f087d48f7b30a44df87bc8d031c3434047fd93a220b21efc94513a20f7a2cdc9d10b350f9e1f387fc87bb247c1ee43b9923e0ee21dfc91f077d0d9648f881286a70f9c1a942ed87ce0bb2174c2e907ce0d9206dc3e701b50d56174891f07ce0d547ef400787ce247c174800686470ba41f3891f06463ee22e6c2e907ce17322e2c3e705d217121dec3e705d20ef21cac3e705d20e52090c3e705d20482401c00b10091fee00588028e2b1c543fd42c38e2a0b0a368c7150da11b8e38a86e290632514418482f928a20ba1f0c9d107c10f964e8901707c9) (ReplayFast.packedGroup 6 0x205c36484ba934b1ecc63c844d06962d9c59c47b388e61ecc60f48c38be6312a40dc75b183d20266358c2515ba048c12b8c4f185621e4441888b1d7a1d1c4048b750e8e048c135860f1842206c6128c4f185621e43078c2102f6240c3a382d3047a00144a7894b184e1f6c27782c90526196c0fa8c210aa62a445fc805d0132230a40dca9d065a2c542ee853f12bd202660f8de701c6036407081211ba23b9c5fb811f0ce63314146861112962cfa08fc257189e42ec7b98add0246047c0918257129e278459f8b531349047e64381231f3e17fc754823d1d2e0f9c06d8ea31d6a3b2476f8ef306d2217c7c48f951f56200c40482f106ca205c1ce8fbf103640141358ff121a207140de85bd20d22d4c59f89511fb620845a88e5b16f63a8408f80891dde18841ac86e91ef60f747c886eb1f4e1bdc7de8fd11faa3fa47f18ffd1ff22d5c58f83e50b36219483a908705860b344e785890e5a1b448418b4b1601321e62c89a498fb3084474867d06ba31f45a8868298fb208c413826c97ef0384071874705a605ec61081730cfa1d6c50f8001184e19a42774b75984a313c61587b31206222c1698add0c1e30840bd8bf718b22dd25fbcc210e8e048c1358257153a0cb458a85dd0aa6316427085430a821f6c4e882c913712dd64a58bf709dd2cfe091826b153a0cb458a8c7c8f6711bc3d98697184d2b76612888d189e30aa42ec473183d1b9e55b90748ae730ac2f985728d572d4459f461196a6267c33e8553184117160db88c288031ba41ee427b8186032c45342798dfa0f7a12cc69507dd07d6320828f013e0992095c40118c2100a091c25904f22a7208fcea90bfe3ac456e408998d608f474b800503ea18147408e830ea6321c6108e6d137e2c2c2e28de71bca1d1c6108c99015e08a4116822f10c62174135823d04ae07140de827b0dce2c54612887902f60a9c63d876901120ea416e812b0246047c30880a3013e3244355461181a61c7c1638412811330943868c2b10f20a9c3b48883120602bc11e80050c860a7c3e5826d16ee2dd461387db059223bc38f8087013e174c2ec8c2913f617ec23f8c3501120b043084c99989e30aa64bc5cb04c5280e0bd8a0298f7127c2e5895e84f709ec43c8c2484f72a744a78c2712a211fc17a80af047a05ec1538c7b184a1c34044426b84d609ec54e4c91951231e263ec7510995022654e82f5184a240c3ed876905920ea41328089080131ee2f983a51289280e1628a028f6712042378c2716ee253c54e82790f6531e62268ca1089531be23c80d908912bde23c827381b211320facc91072a0ecc73683bd03ea0bd44a78c2700b611fc645874683eb0e541d98e6d0e8e2a7458a8c2b04e61da461281f5111631645b38b450a7e09b44b588370bba2ee463e4273872a0ecc736874718560ef4612888b111a1da462c83a9153a09e412b8c6f068e11e463c89a704e619f43398c2109de0d5c0008c7b15ed32461de8395076639b411e8b6704da1f2c3e48c909927172c2454c918be61c82647c0e101c61d6c3a8816982e605a2645cc270ada0d1c3c84c8389de309263eca13185131ee251875a98f32a2422743bd98d6307c6f28a0d077931d6320829e98df2a7413c8c2716ee09b441b83ee98db31640fa8768872b0e54635cdbb05a636f213bceb31d8a2fca12bc25704ee2a72633c697152627522d3c5f30b4d318e42f8f9498bf30a454186df0d5531762e4849f0b1e32342dc495f8aa6257a62dc0d9089531664be897f0519315e0bd8baa98ab028c12e4c4f8e8e17cc11e8c4a8ac317cc1c885cf091632dc2b04c4d851602e41fc4c4b893e18741d28962988f32d42da4c4590ea21dc1464c43893e1f62442c885184931060bc825e872b0e540908a0d1bcd263e33989a6931b26344c78736987f2be467c8afa987b06e40dd83ae9877119c22a8448987306dc0da83ae8653106453a83289867308401d802f03a511d6147830108e9248e2fe892298630c842fe8944985f10340588636985b3094472821a9847309443c821a983b198432a4c1b8176305260cc3591db63bba60bc06d005e04ba60ac3f9194a0fea609c2f7163d30460b884da81ab063406a4359923e0d621eec91f07b90da648f83689023247c40842f1923e0bc2003c91f000d0c8e48f8322981f17740bd84d91966136a606c05f07dd0ca6194828e981722ec28884ca9813240c4214c07861e0be2602cb6f1689300e55d8b651685300617a87b4815b02fc05681da97ff038c02a803097fb063c285427f84fe09bc38f407980ea01e41fc40c181820a3a041c40301060fe2451c33705161fd4451427396a6154c139867d18412fee541867d0e6d259e6158bc313f61e32364cf970d911c163d58a508df705e428984e082bb3b7c37d870512cd056e0ae815b09c12fe62ee825c97ef1a3c5dc4b318d1a2cc25fac697120608525f9c5ff1db52fbe5798d0715e92fae84190850c7e41543f64a69a0fa41fc58b8a6890933e747cf811b109515be424884700be15bc3c847d78fae331c3cb4be584c6097c16480a30e6d031606284e297c70aa41518c3497bf02bc59241f183e21cda5eec2a5030e0a625ebcc2706f2313c16d4bd591be23e43b54b6196922d845a2487d90f621f41464bd3a0ba2622325cf9d0c963e7a5e8cc270aea016c3c849c390e6)))) (q (q (ReplayFast.packedGroup 6 0x14e429b806b004e1bc40234077808612c40328a010112057c0bd85270a76075433f8a83075214cc29c853709b624fc5a589a109f6316461382b108de1af4222802700ee0a2a023c33b183d01164708c36808712c40328a010112057c0bd81570a4e14ec0ea867f00ba076c54189fb1a060ea429985390a6e2d9c07885d90b9617742e98193043623bc4708abb0a76149c0af805d03aa076c4fd83a90a6614e429b8b670d3e180403c8601135e11bc222844f17c22f64013803f008601140238233014e118c22f819b0582049c61b80b30172218c0528657046101e6613866912ee284c5b082b117c22f642c284cd137224ec50884450dea1cf4013807905063002078c67f1506136c2728709010e0974558893f169632e414780a302162b645a2800501e21cf44bb8c5905f2309c15887a908de198c40d8444832714cc29385390a6e2d9c55d856b0ada079c0f28b190d3e309c2328be912ee113c4538b45025219043008b4b080603c426f41578a4e14ec0ab81db11d2086a0afc2c90f9901ae29985270a7214ec11c82370cc225ec37888a305f21af4187830b183e11cc05d87d90c020ffc14b80ad03260a3c0ca808f00d604bc031c05f00c501e617c807905150226258806513fe13bc5cb8b9d1746220c445823d1a060ea40bd85330a4e14e429d853716ce2a0c636867311922d1402f8b4b16a2137c26d815f0bb21bdc16488c103b6017406486ab14561a543428c1f184e0cec23989cb0d7a087c044875b05221e8c15987cb10060a3a37bcb67173a222c5cb8ba318da2d1429985271696137c4648673172e2e741d485390a7614dc5b386950d0a309c4e589af0fb602240fe86f69007043445946f790660a4458b8afa8d5715ac2b681e703ca2c6461388a708ca1a443208445183e03c417c8c8e8c471aac6358b268c0b1aac6358a088b9b2f1437b459d978a207a2c4cbc50b390ba663582e886ab2f1463586ab123e0d522a7cc6b0b990486635812089fb1aac30242cd8d56200a005c6ab00163a9475d429d8c460b32128c6230b1108d65e28fbc82a71aac75140f38d563a82066cbc51f7d019625885330a4e14e429d853700ca153c0a98bf7184e253c3fc888b111a194411a892680cb019407984b1059223a447088ef11822aec258817b0a66149c446888b18b2317c26d85d90bc2057c54f8883047a14ec0ea867f03b62d9c5a28769169218041288585058203342b48c270cd225d427740f3896205ec29385330a6e2aec07942358342255449b40cd97c6033461a40f3989613f2066c0cd04520a743e5884680cb242c258817b0a66149c29c853b16ce313c11e888b111a31644618c5f09be136c1288abb0bba178462c8a8302f61da44da8b450c022c0c0ea81db00ba032407980a30db6099415382a30c82223c2c08231021a03c411a806b00ca25d44934065984e11bc1fd83770176017c012806481e719fc62c87370c9228a4079810113262324513893b00be1692128c5e1111a222c62c8883047a149c29d8b67157615b43b48c270c0225d42778bf911922d443488c1f0e4202ec0f288d504a2076a62fcb6715622d2c5a24c4f8a66149c29b8abb09fa312e2f085cb0ec913f626d8b93074a13f2581c2510fb62c0c4818a8c988f0afc10481da921712c40bd890a8b332d2c55889770b31242e299852704362aec623888b111a2a7c62c890a988f2aec5f387690cbe178426d4bf9911622343288b4492032a0c4804bf782a614cc293817b09bd253e0bd85cb09c91d8e613894f0baa332c1f745ed8bda1d8a5c2cc2715261a443e844b1985614cc29b85f309612dd64ac8afc8093012401845b9985616e464685b0967f307c23c84449603111c634844e95c302bc0974add82e21e8a54fc17b0b96136a0a2c2d5028a2e12512c1810f45278e3ad8444937b11cc2c8490f983e1c34549890f1379249e14689410d2a19cc469432389be249c0afc4db02be137a003c6ab178a31ac00386f70ff60c8a4e7c6230586278a4d4c68910c2302245fc69703f222fa4d2cabb0e8d1b863708358931f2aec3ae492982e62fe2447c12501960a3a442c08f00de2b82404c17b17f11fee7c387af1f1111ee60f8511049a11a423d850e8fcf2a7c61347d998562aec3c347d596a22d0239fc73b198a1cfa15ec2d30e1a24a42d042b9857a0ae414747b382e2223a364cc291272317a355ce97047a3a62308cebd1d9228922d7cc2b074a17cc196458f985618741cc858e897722143ec439d90d619aa196cc2b188e16ba13bc4e318ee137a109c14f025d047e320871e811302246148add0246095c5b3826d0426047c5098c5904d72a0c4c7411f811209ac12b87bc81130e741c68809134a11646e88a8901120e546278c2b04ee252c6418c251dce067c14987130ce621e444187e718fa3af40bd811e84ef0e741c68809134a048c135832d153a2c5412b8459151237440448611189e30ac3d98add16ce09b41098c59147e308413b853f02f6132a13bc4450a8205ec2654089872a0f9c06d823d1d2e3a8c3fd8257189e42ec6158f7315ba40140918f9f04d63fc486881c5037a16f4834908f1dce2d9c13682130f92316475e89a90d56269c5a58e5b16f619cc82a8ea1051a3adc044894b0faa28144ff88071d9209dc7ed8fc705e2289477783651de60d641b488f51ef6) (q (ReplayFast.packedGroup 6 0x1a1605a828a8cdf1a143374c8f812a0232233c46717c532361cc845912390c36615823b076231da17cc30d05f11f1e05a812c8ca7026432941e58f8e0792048c0ab0121321e0d781ad05152826504907c961b2c3483f4ae1983e2c6c57043b187620ebc33587b299070c2c17746e19db61b820a2c145183d31f63e284d083d307a42db41ff8c8209820decc1f037a07fa4cfc9a719fa267a63bc5cb0cd616c21b3cc2712b20d9a3d4c5f30f511c1e3778706890b1f142424965812a172c4b24c7398b217ac1464c718cd616e2636c66b153d31ae52d87c289fb13f430f4c5f8d1e210262ecbbb0ed131260ed8c490f3525c6237897096f72dec07942359f5208d262dc30b0ed5313e386884e91e723f44bd416398560bac299416182c6058461a477b8bfa0c84237877b06862c0a13ac31704e917e65a788f30bf1170e6fe814f1bf515662718c7309b90b462ac85c308b60b443174c4d91ca25043e64c458c1a1d0a61fcbc31855300661583a506592a9615b88488dd32a9460f43dd8dd20f72361d07d20fe16f429285230d852fe6366881a9147228c60f4bf7963e13947fc47b3835a1eca139c47304e52a6e2398a9a97e30b5c0964beb88e6316a5e2c59b20e91ba64e186e89767255420d4ba385ea30525c2cc1f017611cc2fe8c270642292c581875b00ae0d2444285a496f33e445664b4d85a60bba387c1471869079e61585ef03cd035e387839501ae374259fc225051d2c9e175874290db3bcc1b447cf90da23943e74b0f82f6325a582ce8b01e52c0e19b8c4c95b305bc52245a98b9e16a23bdc321066e1dec62645818b023a0a566cfa704692a9616b833c952b08ec2f9859694db0ecc27e4a63847e090c1454a35874a26aa515ca5d0271066e541819a921725dc4854a2399120a5a508c2370e4306243904a09921e41fa4f2c88312f5098612f8c7104c1273e27e8eb2864b03bc1fc82f50649272e4818b54938713f431049b9871a243621c8402910311bc2398c27121a307a43fc8fd12f621fc440860d06c50ca67f78ff113020ca24c7c98f1855247e2f9891e865329ec194496d963e3dec7fc8f911fc6253e7d382351f9d0e067ce83811f3d0c3e187823485072efc141488586ee22141fd493b9d023a0c4df82b304a11a9e61288fd12f5100e20183ff06261a9a1acceef06b1024604887a08b2f2b0455d8596926f3084105806180c2075a493c31905f120065548800923f19ac4b1491781c202dc096490f8a461494147419b885a066a485caa916ca2002480c30b11fa296464480bb052d233e346884280ef3f447f18acd00ee3fe2464cabb0ec51b2e38b86ca8f7f1e9c3df87988f6709143d948a79786270a451c0bb1549223e2e686fc90b32e8442747f78de61fda427c9030de233a41ae481f92fe13ba40dcf73000d07e65d081f89007116c317472d95762f9c53645cd8dd617322f5c93114cd14ce6158bc316f1149e62c8b4486cf19445c240438a7214dc39682d3008630ac612870d137a307a023cc2b07323172021c5390e5a0b4c29b8c250e1a307c19d8043184223a455d85330a4e17ac1b3823d04761d94023817d08f90d9e0218c2115762d9c3b183668bd730944418b0486cf14e439682d30a6e30943868c1f06762aec02185330a4e2d9c61382bd08f21a1c2248367184a30843888abb061625ec445880286cf26f405d833d005a015c1b383370562250440d8be70c020fec3218419024a17ac13b481b8ed205cc023480398b226d23dacc2510f21f32355c6ab195211223d4c8c50d511e8e057828e8f3f2f643b4472d8086308439688e918491dfe0b987a28e5b086c3bf804318421cb46128131111a31623bfc72d1576010c6108b6713691d8e4bb8a628e9f308433e8b5104390fce1d283f28e9730946228c2c8e5b30ac2998537074a233a394c6630b6d1c263e08b17187d19de610884f0cee1a0a37bcb150fa50c8e73683228d7b2e6435dc0ef0c851aae54484468647153c19146878e1a2cfa224ca89089119a636889ce8ccb1b7c48044e593020a3c258cfef08323fc2257cb4b12ee2d12191c4fd1392188a187cf891efa3e444f242b9952a1dfa141c93f0c9109d620f828e84a321644308290849305bc2574233983e240c48742319da20ae476941ff8cc619943448cd30e51072e34381cb051907b60b787a283cf0e9417941e597e20cfa0cdc9170cf21aea0cac47312d9064e0c3879e82cf05ec02341578752288a094c27503fe0a42078ca831451029e587873d0cfe0752024c763052100d601a8048814b1d2c331874f1699010e0218c248113309c1f78ccb0f6901e634888c880ef103c7e2406b83da2462032d06920e22faa022c72d04a1010e29985270a7214dc258817b00860b4c3868a47183e0cec02380650a4e14cc258817b008e14e402182d30a6e1c3460f833b148e1c44389823d1116220c2778c59126218f462f82f5153e2fdc26d87690bb2177430087bd146a11cc05d844907f604a420c804502ce00b43214065937a1d92023c5e1177e136a022cbe306460b5414d40438086239425888790f99010e044804311d2086a021c4b100ca02240af817b0a4e14ec0ed81d500ba010c03b85d90b96174c124804716ce2aec2b5856d16321a7c61382c117c22f644bb8b45169e2d2402287cc808f2ecc68189fb0752) (ReplayFast.packedGroup 6 0x190446a80b307d60a3c226817902120444132446193e211821b0c90311d90b2e2a8861505960d82376c17b14c919c6169870d183e016c37442538cfa1a0a108ca830cfa08444988252842323a44a082110f29094e12989a08b6313bc000888b142618f41c782f508de21ac68c8c8a837730ac2198d1681cf28d44748d09093e15b430e89070376127c30e890701ce307c23c85cb00b623a4684823d187a1a1c2d8835d05ae1f1c00084ef0ce22d4434188288377152c5a9867d15061d3c23e86330406340462c8931127219ec4a08cb281cf28d44748d09093e15b430e890701ce127c30e85cb1a1208f40dd81b90be61bb2073c54b16a619f4541847d0c66039c10189391a0131ce30e8920909705cc31d438b8716212a1d6c3ad18e5031606284da9a3b34743f34d098c3a23a41d28d089a3f181c68ec0ed0f21346e18a850a9a3301641454d11847a2a82671c4ef0ec9249e1d1892697df16244104b758476235251ac61d14690e7e531839e95c319041c18be291d706c444382048f2723ac3c9438191ae111a08dcacd16ea0e0408d823108011ca63e58bee81cf1c34474821d01cd131e159851081cf23a439440cf868e131c06780e7127b307c02d84a30eb61ba2263c4c70e1a23a44618303150619f43198c2b02623402264c46f00b602ec16b875b0271131e06784c9098e128c23780e7118630ac2b6886b11ae1d4467f8059009a00c407a864115c205ac49e84a301ce235c29f84d495c30ea42268cf9127b0444688416b985621e45e1876680f7190403d828e819f11bc68c88ad183e016c37482d7122e02ec09788e905a6230c6158131019d053e60f8ae119c5033e60f80e30ada016c07a82d706062fec541867d0da61ce449e8ae1029e033c147816b0eb534562fe8d149a33230c6158d19111a222c1818d00850309c414082629a3323a46764d1797ce1a7a0b4c23702d134561908bfc9a27026c0694d118212096a685c28b0cc205a227dca830cfa13ea67dc8e9177524f65cd8cfb13c224f2684c6870f992eee4a087cc8f272a043c94b7d985621e45be463d8c7a33c4277479397761e4a680ca8319f9316e62d812c86132a0c1e48151060a0c2422f4cff837633fa3f4c7990fd205f427048ad983e016c16b8d0082d705ac45649f582821252230c9f5186d06160c2820486130c242304921868e2482683c05915a101ee04d807a9a0708ec2f9848a97bf180c582875286f710cc533418b837208fc0c5877e81eb03ac07a837a8277307c09d8bde9a03307c23f88a2961b2c3483e47c7983e06ec0dc828b0eb61f1a4f1c47913c533fe0dc828a99fb19f45a88c59134133ee02d84791736277c1bd4cf990f2238c6764cf7875226aa679cb4b15522d12678cac312e91d9e3b38d0f0ec933be60f80d9183e0b5c05d847303e533b63e68cd90ed50da676d836899cf2b0459c4ca990be32a2672c6790ee21ce253cc71314f1338e0a7828e85c306bc1704ce188aa119463c4b9f973e1d0a66fc01b003200744b94cdd9f56033265cccb9184d249e1a189269983309c4a389691981336e6138f870df2173266bcc59091e0ac43ad4cd590920acc3254cd3876604845138de68d9329d4364419b92ee066a668c47306e90246048828a938b0b144e24ccf871a1164666c47301b231e2665c941185933266f380069007239c3b543618bb2200a14ec29d06c1236e17a88da998f30840bb84df01921e6a65cc42d197116ee11d85ba8bc7309c54985e28837309c4ac8a930835331634a8bb899870bd44ac8bca998310b402441bd836606f22eacc27085a1754345843487c33fe41f04cbf80ee0f8262fc90318bd32f647a8f94997700ec0eb4aa5954a192a046c247011932e634683ee9947133427f4925984e10b4492868d0f49171e2e38ca2996b06d40f64c6b8db631aa659c1fd052109260da82489963057c12e4b759efa3dcc11a47218be6091439042e7851a1a5447e82e687b72f9c5ba436d86da0f6a57ac0b907fd1f063e08af490af1b4c324485590aa215c61b4a79950619cc53c4caf91ca1a02655c121076532a67ca8ca79f560d4a652c0b50f41328e2e0813e99373dcc11a4c99824a0c4c1fd4ad593d62b3248fcfe91ff91d5e05d8b2c8dd71d6c3ab42299d0208a474142358dca2b3411a86f91f121baa408c4990b962b523dfc879148e30b2385c021015e190a2c0c5811d011646237859083971c4c0ce81ca80d3017c17a80688b3b2afc43a87be80f325e43858078877f20441df42f185e20efa1b2c81106c90eee1788364853b0a741dd436d853a0db2066c0cd0b3921f60668fd486a703347e9415386a6054a06dc0db02a50da677a836881e73a34079456f8476247a19cc3390add216642c8c248d0f0b4c34347bb90fa1eea62ecc5d1855313e6278c2495b308dc56c4283850630a248bc917183d16a62d48c2a8f9f1f3c612484f909e3092464cb651191311e6238c208ac3158461545a78b4e30aa461c23b11852e2e20685fd071a11bc05983210809244e0ce89128daf008400e86d6900b06940d38804925b125c0d8855313751ece25487b285a3184c16846658cca30a2416c49b125918f64bc882c871f27fc31e42f7871e2e2a03bc07705ed020601d813d0416013c0404c738c1a31ca64bc20b0d85324660f813f141d2a6660f813d1531))) (q (ReplayFast.packedGroup 6 0x21ec5e68977168a2d4c3dd84cb09b6145418182ff0b8a0a2c01a8511056612b448a8925052233d43e944ad88f2336a0a8d08f0ac625dc5b78c29184a16642778b450b9e2d4c0bd8c0f0dae0bfc3ad86530fea1714145803513e219040578311013e0afc1638d4508460542246cb6f18f911ee84190bb0cd1111e17d89fb1852341422389051849111e43d8ac9211e111c4ec89db0afe23e461244478f0e187424f85f30b750b964818c24804b307c34b82fb004a309448182e485f72814503828d0d2a34f46124025a11e06c44fd8c29140e34141d48a05184a009416984470616240c41a883d1076307c69e80e301c2133c17584ef126a1d2c1588131043605f414587f50592173c188847b095a0bec0c78567110e23ac0ed805b0a563504613447ba11e16fc2688d5e888f3094169908f036225ec67487db047a2e7444584ef059231645138d3d198a196c60f805f107e20dc6138a2d05ae31a45a283470ada0bd42c68d1d16a62d2c57984c5181e32545884025984a423c0d88a05140e27ec6148d050c8e30945028a0713f630a468283a917222e3c4bd830b120620d441e883b1a7a133c49a82b102fa35742cc8977019e30145a98c1f0bc2423c0d8833f091a158c26584db05fe194c62387f5138e29542878447006a009430a847a8c8f35844fd8c29140e34141d48a05211e0c2c4818835107634f426782eb09de35743c3833f0c3a17cc496879d0c8d35864bd823d10f22e7444584ef18b225045138d3d198a1f6c60f805f107e20dc6138a2d05920b5c1a3856d08f2351c17a865b0b1a347457984c5051d357e17a8a2c9abb307c8478c27145a0d1c2b6847900b6351c17a8d1d11d6063c2df47e1920a1f826adc3470f19356624f89069aaf02641e94d55813208e412e457b98422d4433e857a91e330845a888f08d7f277435f4d5388ae114c58c450f88ae114c287464f89022a4c3278c789aa30c042ac4d4f933210b44cb81fc83570a940d54d4d82f617745d4880886230a9c1884d4b8c3a17c42dd42df9fe2260416f4d4990f22f043c3499d80ba267240ec82310392e6e1a38c26945b309c1a38a2c93cb27946124a2d8ada2e6a478c7ab11e11f4e51687d29a8f307c23c805b0499351624b850f099518be30a862e9a87027c12f4311813e096a17dc2fb0621350684780cf125a3082261c4c3184d34fe0be84ca9a7b25fc5dc44c38d2a2dbc26146c18f0e1b042f0847486cf309c5b2836689bb0bfc26e4ce986ba33a41774c7f98420b140bd863d18fe074a686cd0d167934ee169844c95ef027c20683d48f1b116457b409790f22f043c6408d812e02323efcb650fbd319e60f847f025d26de17a89b70f210cce613846f0665173e2f085cf0f0d0eae00b8011075617cc1fc4abf984a1c346164a6d9cda308472c875314d916fe55f8b670b7d299e4998a6688db2ddc6334141983e050423681329a73222c21047f1984a21e43f84a6185d62d445304d379ff62c7a69ac0bb11a934ce01b802b025d03ae07584049a63014c2c64d2f854e0a62696c2c911d202642e2805c8c6301c43184d2b86fa2f8a694c071137d32c60be8cb0997732ec1474a77858a29da693c18311d5227e0d8889e9a4b154c60842ad90920ab4594463b857e098a0bac7c5126901ee162864100f605d431d4d2382f61932073c0e7185534366868b3a9a43023c03e83fe82a30f540a880d282bb3ac43088ecb02b9346600f8019016210e41ff4d17859208f43e64d0f80be1a5c1994d0b85a61112684cc210aa605ec44381b116d1227e2a9889e9a030cdc4914cdb983e0a2c3ad8057049932ce2888193851e19040c94c9f984e0c842378bd1016e2532407c17d059200f440781d49893187434f4c3d8eb6194a601c86b04921fd25f5c38d17d52fc643589c694a72a4c3778a52971b307c05a8bf096d331246104105820204140ea4a65812a1bb252ac28b0fea2ffa51aca830c6527c624b851112bd271e3a88d0a938b3dcc66d41798db605e24dfcc2706e2327c1bb49a181321e8249ec9bf18421d4a468c8e50bba027c065c2c911d22da2061c0cb01860a5a414cc2b110629523e3cc21059205ec0ea474f8c0202ec0774671847a21e41304451871a11422a8cc2712ee2d942a840c7983e016c2d240bf817e031c14b463d938a30822fbc6f1183d16c661082c5138d1546613895915261f42289c97716a6154c60143eb868e0af21aac47318f10b3e7548ebd0bfe0d52018c3470061039e2f8848a8063039c615803110f2238c3e680e7185600c443c88e305a633e43b58c1f0616016c19e4179950619f439a411182f2144c26e40cf85d61d8a018c031183e016c0678111124e1ba40b4875a8223128449e403181ce30ac08880310ce223a433e8a830b6e0b3c07381110ce200c4474867d0b6e0fac2a842cf971a343c446888b11d22d441678c59168a2d742fb4551985622344458abb16a2317462c8769168a2ed45ae8b630ee50fae615888b11d227fc509835d0e9225fc468411191d233b2018c0e707d62b043ae84a30942235c61585510c0211bc435875119fe016402680310b6208f45cb863d0222322a2d8c67105de240a2a8c0e707d62b042518c2b0d3e21ac3a882930b610fae07381691856033c493846f10d60a2c14980591192322c17a838f09de23a467641118626) (q (ReplayFast.packedGroup 6 0xdea3cccccb1849072e0d081ca888f08e4223479790f227021b3c19d06cd1e4e57b8c288e9f2f9c3a740cb91ca032a3c4c8e90f8d1e0e5568a6686ab0ea41aa47678aea34523b1ccf918490d8638683608967340c615418b8966062a3abccaf18491d2e6358c288e77200c612472d8f7e30922f5c9f90bd51c764fd872c8d8f30ac3c38d050ec90e865d78c2a811b0e840464683913e3082334cb5b0f2505a625181688cbb0d24452464799da3092318c9ff19e117e611c8c8e869b0d345d245cf977a17e22ddc811185516ae4fe87f685bf0b7c7f7458b97be2dea2accb831855145600e80191279141e011801f127913e62fe83fa898f309443c88e519d9029e39d82c9014d13163ab8c1e896b307c16b831c891f2d94257448d8bf6179c58c4469887204aa223c0b90d8d10fe270899d03b510be4048d2d16210dbe5ea8c2486470de40198790863b307c05d8b9885f7322412e42e591123082171cc25026213bc67d426d864629b212fcce3185505be6988640819f309c1bb8c5106f102d63b38c2a804b28144fd83a91a0a281c0128c21016a033c16981651541033e6128c2116a230a433e847d11d21a0c0b788530c1e307c329817d184a423c11e82371a2225ec67d87f50e26291c1858823104e1eb42e780cf136a309c24784790a7e14ac2a387e909b603e417f8661095a00d402b8cb3121e0dba0b7c16519f605bc56485ce82df183c60f865302fa3094847897b19f6208c413819f05622b243d680cf136a1fd4613848f08f214fc295854718f21fa426d80f9078e0bfc12f828b006a19020b2cc21184a23a433e8b51111613bc4a08d3d0a0e1f6a07acb6f0ec502d60128c210fe20094502816f18422d4456487ab087e208c3cb88e3184900960128c1f140a289c030cc25120613bc4bd4025804a27ec6148a071a0a0ea450280b500c202d407180e1211e00946138c2505a627ec614834708f234142f08b91171e25ec616821b15420b24136897f1a7a017c41c883311662d145a98b4b01ea1d440bd85c50cc2076402e816484db27ec8478c29184a02d45c785e1099e0ac43ad80f516ce0b92030cabb05a601848478c2703ea2d2c5b38b4512fe1d2c8478c25068e25fc62c84ef0f0e173c30e823b096a352c58087c50b7e24d418e83c71961018607180e1184a0b4c6138479211e0d1c3ad85c505620a3462c8d3d0cde017c5b38a3f19e62d145a9875102e2132c3308ad90bba07b43848c110f96060418088b304da0a44159828f0c620182123cc2510f230b20fac5dd01e905be61288791995059632d8b1082b32d9c12340f585fe348a05acb67211e00946138479068e162c30e85370a5614fc30d89fb18520ea463c845308ae30945028a071a0a02d44bf8c59166613bc3c3897b0616240c07a8a051a0a309c61284ef08f20d1c2c5861d05ca1e1a07ac5e118b225fc277908f1666309c23c834701ea01440ac8639171611d20acc5bf0f8a05d417a8afb02fa2f5c2658159121e14840b240f5984e26dc30387910b4a09342df80ed00de0b8a05ad08f004a309c23c83470b16151c29b852b0a7e0ea461289fb1852281468280b5047a21e45ce84ef168a26d41498d3d144e194c5a5805f0f2216942ee817b05ea2974577896b181604da05ad08f004a309c23c83470b16151c29b852b0a7e18741d48c79151227ec614878d184a28145038d05016a0bec158823702de0a344a08cfb03da34f410d815f0cba060455d8cf300be07d42e780f509b50bee1d489fb18520094613908f08f20d1c2c5853f0ca614dc55d8b4505f60bd43c8889314410bee1d489fb1852194c8478025184e30941a3897b12060c2c23c858b0a8e14ac29f8d0516422d2c2e7895f02f6136c17f828b095a0a4c01a84cf0a2216fa172ca0509de281c68287c502ea2b3c5208afe848f1f140ba8acf15f505960a28c34826f243c54e40b5984a25ec481890511f20c2c5028a0713f634141d487bf199630b45a28b610f0e067c2bf87bb147a17845a78b4b033e239409b86d909f21e0c05a8734826f05946148639048e27a452f87b70e3a1e3c4d38a57026d091e14880030cf22f243c489ef08ea269c05187b7060610bc1e941658b7e05d44a8889d17920a420a8c5151a7d04de1818558816b26643db402585f6067c50289fb075234141588ac9004a12340a8887b12f6309450289fb0752341417d819f05622b24012848d02a202d4169874a816b0bec246908f140a281c5648b6f095e125c4bb8b4516a6067c53089fb07523414158802502a2111c172830b0f7621ec6148137068e15243fa87a5016a017c41985ab025a1e64240817d124a132c52e84c6826f23e43f082fb091a27ec614908f16de2b245028a0712ee2d145a984af092e18e468283a9033e0ac4012815110f62f345b08a61088e0b9418587bb0ac6131405a8247061600b409b847908d21e9402f88330b561e640a5803702fa35140e9861502ca2c02123c4750566024c3d082470f0e2edc2bf88131516249423c8b25049a2c6c02f87b7145e2752262c2fb091a27ec614908f16de2b245028a0712ee2d145a984af092e18e468283a9033e0ac4012815110f62f34172830b098a05f449a88330f4a2e5425685c5051600d423a44c585f612348478a05140e2b245b784af092e27ec6148d050752067c158802502a2) (ReplayFast.packedGroup 6 0x154c0bd825d0146029a117c22f082508862e584b2837f0b740e6411986fe34aa004c0091cb623a461240d7984e11bc19840098012239461240098012035c5298c2681af002461583a50b1604846f2847905920bb41ca8dd1001230ac1108c2101b2099430c8613047617e412080390cba0d2406b8e6d1cee2c147408e83045206fc5ad8119072a3744087844c8233097408c85c1174d090616482ed0b160e546e887330e4a1cc40048c2b0442308461282650c3a1bc411d8283150e0a141a585cb048229dc043810b18522dfc20c8d0c850b162c1ca8dd1001230ac1108c2504ca0a0c543823b0242379423c80d90509046612e85c7023110663358c2116a625ac63f8c6d01f239b43dc4285889a172c55342839856187411d858b0242379423c8c21072a374406c894d089a043c3a382830b261bb2141c23b0b2d04f609e803b023109962c581211bca11e41ca8dd1001230ac132858b0242379423c83951ba20d2437a426584ca298c1a186f484cb162c1ca8dd1001230ac1108c21059225943e3422191d23092004c0090b1630941ca8dd1144e23a461088e5120625ec030823d13fe21ec61440098b160bb45db82850f86269c7368e77160a309447288ef1d023a0c4318221184204846f283951ba20364399872f08e60dd4614886b0b8a0b2c2d887510cc2280c2c0855304ca1ab4004874c84cb30842e288e51d063a045ad83951ba21ccc39782c902f61e242d88751020a0454085866117661ab4141826503b210644fc476d8d2e1db24fcc49517c5269e0908de5072a374461089f917e11f0e4748c248f7339dc49e8b04850b162c1ca8dd1050a08f43dc8c24850b289c39887250e661cbc612860f0de2018412388e111de3084446888b158e25f459c8b6116da21ec6148a29176a24c461b87c3050a269a3dcc90312f51ab661486ad0f720c0c0b34bbb944e01825dbc001144e0182484cc2708f22422076cc27145a0d1c23c805b01da16325d9c661140624f21a2cc2706320d143c84a5b9cda1d4c5c1493382ba21b2305cb4b1266182a2cfc6010b3e1df23c1c97d0f05294e615823b16de0e942f98a53185617cc11d8b6294a71d0c5608c92921b296c52945b58b6a32dc24548a586062292095c439121a18040954baf80320084588426d84da18825d2c0b300fe0a6a394cbe1043d04ae201812b18c20bd4189872918e92e7647088ef186d2e6e5b38b448a5b0d2c5a9852d1675205e1d58894870311641c04815902a205c3fd8f94972b18745ca446d92b211b25cac481074a2e3a1d5c47f01760c641d543b3872a0eca549c39917011db6549876c97232fcc1ac4b8f8fea1bd25c5cbb3184d2e0e73b8b04970325343c64b7b874a330a5bcc34716e72aec3a34b63985618746004297861623f414b4b5b845e214c6104b2b85aa32421f9cc2b0c3a22541f94b1b8cfa2e02129cec91dbd051e5a8825281a7051c21180d2813b309c7c386f916f101fe03f809d07fd11ae2358407025520061a3880088d30e342344aad8cc62ab257dc347152d2bde30085f30f0d2bbe1f98c2a93831a2c4e048f391e630aa556c8e515592426613831b17a11c1e36d870690030d2c400436b86d6307a15ccbed12122d8c15c40ab815630aa4dcc46f13711f565b387d48b2b18042ca4add96ce2ce2243ca83090d2016561895510092b3e2f085cb01692ab636c873e8427307c0278212850319ec14841738efe05cc1404aa18bc21724363492785fe249a54bc46f13a12a2e614838d07b10bf621988f285f30bf417c47078ede296c3834a6d98b228fa533c67316fd298617e8c068ab330ac55d8558944b021c21f416d82da2892522c1731489297e14689e1198918a66128628948717f45214a57890231e252ac90306160cf2213c5ef084d1f063238c1e8bd72c5c3e0408b957a17aa03ec07d01160a5a313cabb16ce2d02055cab101550b7e313800305bd28f65dd8c24945f30a422c83d694470d3c1d18d0a8f430d4401a40ab97821b1a049c09301561e82510c08713e127e61a88b2a93df0b4c2d08473175927a6389871104a927064ee843493770a2c3a88adc8c9b0bfc32647e38fc60a2a4dbc3a5179d26d6613847f06422f421edcb6507b5256e4f0895a933b2aec5b28b38931730a41c68792924b288c14a491595762d9459c45ad847a16b2479cbe70ab233ac3be45ad8b5a1df2475c23d10f221ea469c32108fe1012454c28f0a223542452c67f134d1ea611d87a8913f21e447288a8911317f4581487f8d2e2ddc21d412581ee049426c457985921f6a255cb730af1079e61584ab0c3a079a31cc5530c7111c630d84708af32a5c2bc485d85ea2564095451d85a61c3442e8c7889230aa4248447188e20732248c51d092121ee162898a84f3001c13c4207984205dc1038b688097012c145483f9856284c299483d9856133c34d4839836226ea199cb9b066509b61ca826c8c4717746a146058c0a188c6104837864213e23a0c67d11d21d02411c28d0d1e234a349c9af184d0566349815882a7054c74080db05da396c72c8c851d05117e6148a8508bd20464bb8a6082eb067c0ba414f8eee053a401c87f18491ec611d87b0895b12b460f47f799fe29523f4c8f3184919ee33d8c208237046c6134211842230823e9ccfb18491f1e63b8c2a8f7f06cc65c437b834a))))) (q (q (q (ReplayFast.packedGroup 6 0x26d2066ccdd06e20332211c70d12060bba1eacc291632354c21183d490af03cc52d8e5a908f0c842fe847f18350a961528c4085e339b417847fb994e0d4c1b8c7fb1f210b6e16d8c9d06e1174660f847915310e4e60f80bb00590abe08e85e7055d0cf660f8057067902e605c83931341147e6148a0110ad0abe157851f0ba11a8661085530d411f564e789c90c051e2617588b68e6f068c0d2888d0fa5189e615823b17e515f66138017002a2534484443d86160d721bbc8e91842154c3c442fb85920b1439b41c7910e071c180810d09b1040605d88d91912282a01acc2506ee0bec61083a7074600d44e3800f02f6040201ac3a518562aec16b80351116223462c8adc86ef0e946158abb074e0e8c264800f138e2d9c3a1410185f6308408083a5071a30a416b8035047a30ac4c78abb075214cc46283a70746016c23f894d066e1d6c1498bff0cba0cf42778975071e24c438687770cfe2a0c17a899f0b6e1cf41bb838b0592028c4fb42fb874a0e3461482d7006a30ac55d888b111a00c45534101874a30ac55d83a7074633fc6438c210fa9032e1a5895c806b0bec1d28c2b15760e34614805b006a30944c789b70c020cf45088337035e30844748646806b309417d80cb087a0e946158abb136e2fa41d4859f071a30a43b28bc314220cdc01a8bff017624940c1805b08fe04e419e85e10d36189c38681010eee19fc31485b718420b240bd88bd051e0c4c64c80f7110a144c26c42fb874a30ac55d838d18520e8c3ad8c25131e26dc3008a1081970e946158abb071a30a41d483a700b611fc612898f0a6626dc3b286010bc202ec19e8a110272253419b8bff0e1a1ddc35581010cfe15f439e85b71842028c16480cb02f60bea313c38d18520e941d48b92872b08f418582ee81e70e5458280f3178e0eca171c8471852189c61288c9184e28fc4be897f09de25ec61284ef1206307c32982e30fa60b4c1588a5500ae287a423c627184a232461385371576328430a861b0c3a00c43ae866916ce28fc4be897f09de31243008be117b22f9c6308903183e02ec525890117561f2c1608517108e0b4c1714bab984a240c60f80bb0616309c23782e305a6295418e8baa98c3309451f897d12fe13bc4bd4bab80ae1984321829b17562f8a628c401127a270a621c4fd0bfe3062438c45910e130f658289d3024123ce26788f2982f11bc00e831308d11e1e2bf85850f0d2eae5d58c268c4f2d443134bab86260dfa195cc1f05ae0caa570c5dd17551b1602d88408bdf250447486c48b5330ac2f785a889070c8423f84829337266c1c38640933734ac570474d8e9a266a333cc070c21120e613875f0cce0a2a0dfc483037d177e5bb895913a90f6661a8be30bbd0216614838d07ae0f64042828e98233af42ff8ec506d103c60788c288243048458280f3178e32aa178cbd11cee03cc52d8e5b19550b3616682f085d32f4417443539f5a0d4a43ecfad10f903367d680cc91eb3eac43e481591ea2052607c8f51f2d217e42f881486b33b741ac415382a63ad2605c1531d6d002e0a9800a81b7036c75a4c0781b63ada30fc0db00151816302861e8c43181431046038c0a3aca1cac3950c050f9e1ca83e68243048430140918eb6024217ec2fd18552dee2f98b7a92b7069c4ad48239742208a0bac1a702e929be5378c24977b17cc5de4341958a0d025d7c01f175d30166a48c2a948b08dc52244918ba612425f9cc431855123e554848e8f6312643d84bed8c0234d23dfc1a90f7d072e0cf81ca905320a461547b58f6a3092329c0e10ca517b62f68c1e86f706841bd45b58b6a30aa3d0c0e30f4116b656085ac8af30b4c2bc408b92fa022a1b3c19f06cd2fae4bc8cc490eb21dc43a8c5897bf2d4468647418dbe1d02537c71314dd2f563868de685e3201c178493392ee22da178c93305e12f4609083e684a73af42ff825290532aec4144bcd8bc2172c1d04a438492290a359c3030d652ef630087d8976f34cc60b81d2973f230c5cf8b669767307c0588d21025d2e9e1648646974b240c43f4b8d82460a425bfcc2103fa15ec58d82908f6b238c3da46538736194a3ebc7d718412a1e60f8479150d0d063e2834096db23f44f24b5d8f6625325adc301024a0f4a5a4c5530b8a152a569c2b314112a9e62c895c950f307c02d8b8c94ef0d2c4bb878d184d29c61d2861d135d294e66c8ba110fd07362b581cc945b25ac21f42e796ee0b9a4ddc5c5137527e646189f8945311645f549f995761d1a4d3c631051903065d280c08dd3307c02d86e881ef0c4c07b83fa908f211c422805f14a925ae07c84da92c708ec4b149658c3a05aa43dcac115762bba431c0c5051d20de237837486f7069c267837a8f870b4c3ed41fd8cfa07f23dcc61d15a51cce60f8c27145a016c37483190eb50dfe613837f06f1024619b8090806700cc03785a48e63307c0588d21165912de60f80bb08fe2c94047883681cf30ac2e584990476039a1f9c017001e004c61584b707e51cbe0718c1e8c5f309415e88e50f99025e5f380968bb70d3c61e87f488af176c16384570c5d195e162865685ef0d3c17b4725984a222c37845c7847a0b4c37845c185a60bba2c9cb5d16922d122c5cc1f08e604ca20cc34b08990cc67f78a711fe10a1661589fb16f90a0e5418b1a84cb20547b9885e8483) (q (ReplayFast.packedGroup 6 0xb4c4fc807d112a2aec37581c1183e11cc43c8be9108614a45e78c290c7230bc25a86c080fb17f40c789450fc625bc26284b500fa017c288890905ea0fbc4ed89d912f60dbc482878683d7225443c88e50435070644a81c10ec6249c60f82d70176070444a887914de07ac61482130f6a23246134213912a0b8c0e041eb93f219f443c88e5178628d43ae843317122bdc4cc41c1912a21e455f821318520e343758c1f08e607ac44a8c210382167c05d8553175621e44728abb16ca25dc38282d30a3a342c25a85410b322e6c4bd88350db218042ca8af305ea031442e4705912a21e4472821a818b11a41db80c4839b17ec0e64213912a239436f821317f9167e2a98c270e66128c1ab41eb8dd630842a9889510f223944d581c103d6239436f821317f907ae614838d0dd6328444a861d183e02ec23981b1175621e44728abb0b9e34f45b2897704360b4c38884bf12de131425a8b9b06de25ec0f585930db220d44828601177a167c1258787128224d43c78705113a19fc39a41c191ca21e460f805b038126ae60f8c2700b607023dac8950dd60fac3da492796da22563758c2b074a127c015487d83ea2d6a43ac64710ea3432375c6eb189d1f3e38681c315591bae44a8c2b0dd6307c37482d30756016c4d587cf11f91fce7ed87f2873b30ac1d2839d005501fe059807f11a91fce3f983711fcd21567ed882b10423f9c2078fc515b90dc647a837110f91a8e351833110a91e2e6fe878b1bf51bae613897716ca23945d58d3d116e29fc55e8877154d165e60f80bb08e61baa109cc1f08e602ec16b84b504260b4c39f42e196ca30ac1d28c210be600ac11d886b0b2e05ec162866b15d60b8242ac85510b5227e5fb905c912b2fcc43c88e50c8e307c02d81c08fc70b5c5d6889e8f67197449387b3112a1f8a5ffc46f0626298458147f9874a0ea43fc49458bfa0c8401a8944965b0e941d4816a93331f2c49246d9983e309c5d18d1901de265c4cc828f056e353c21682d30db22cb25fec87915762f0c57b884311ca307c16b80bb08e62ff40b583a901de20c4398828f030624925fecc1f08e602ec16b8abb10f22f0c57b8843074a03bc3d44bf3984e25dc613899c974710d41f784811745012e4a6804a8df7172c37d4bc79da60aac768464b8046008442441a9835206cc32541c9838a07243254b1f8032006c42440ab985621e4055452998562fa429446e59ee6326c372887c93fb271437e407780ee2c7a3f1c8d70fc51b5636a89fd14350ebe1d787b092cf30ac5f38966812f30ac55584cf012d2ede23783470b412eae02f8bab05a61c344b74bb189fa228a5d5c83b11ca0d724b7cc1f08e625ba4d5c9ab183d2bf673b8c3c955b07145564a0b90f230aa4b7cc1f05ae25ba4d5c2d713550cfe75e8a0a843325645b28afd04320cfa0f2cc2b1576079441e4b9f9a4e0a3a5bac3470c3a35625aecc1f0eb62a1c1454b5b8ca6271a1abc34706ad29fe5b28c44934729fc4ec89a2967b235c6464b3b950e2d72584cc2b0b9231c2577c2d30f992bb665e835295bb3dec3fd4a0b939e282a421c843131d2a9e3e68aed1281032e1a380ca9533342c3e641c1983e02ec0e087cc924f129c49349ab983e11cc390875b12dd223e44783de914f25344d54843973e229a3fdcc0f0ff51d766158a1302d5021652e80848e1728040b546a988661d72322c0bb0be62dd22b0cb6515d914a66158aab1809088611d85608383307c169847318b504be5ad8c288153180432286a8806f0064385402b844230aa014c029185625dc2f983a516de08ec29485cb091500a60548029006e00ac6128977183e02ec097830b17d625ec4468788805330840548c1f1532309407082d30aa601742e2800117d600a427782ef061602ec6994029985618744bb802881532a6460f8b6f12ee02a40e0884316de14ac5a98b3c908701742a38b39184a2b1c56482d301762edc18582ef111a297a0e0cb6f12ee30ac294823b0be60e942e5848a815330940548aa712ee0704036802f15322bbc610805d00320074553888716de25dc036822d005e2a6460f8add0d2a210c18580bb025d2bbe1698c1f05de0c2c05d812e95bb22342778789000206d43ad40a992ee30ac5b7852904762bba014c05d16de14a4615802915ba02a45774add875e172c2dc41c1984207045a988bd16de2cf2294cac115b601742948b5316752b6e560854316712a9e56d81d295332a6455381d315b730842a98b6f09492a9e017806d0b4912965a984a4953300ac01b85a48b63308414585c50b611f565a985531675044e08581130e3d17be0cf81a10bdd153e73682f10a9e1f5252dc69f173e2ec21eecebd0bfe0f72508c61d008d0d4e4f5835294173b14451c5ff1831120e60f8473114511d67ed8fe2887302ec09644058df611d21e8c0a107a10a6e18588fd053508be21c838d0809081e6108553040d08a67408e83045208bc49e4283984e1594241428198420a0c14046c580be1b124fbc2c502f6154c4dbc1b115b522c60d1819f116205d2438c56918691b663c286d90e6906560ca8c1e8c1321c4614432f9842238c19741fd83fa18224dac553153d2686018865d184125d631089c31616160212ccc2716ee0962484c56717f91e8e3d18c74917b30842a9805c80ef3f6c03b484990922c22442cc27068e) (ReplayFast.packedGroup 6 0x6d40f687cb09a11de61b08c2505a623a410d42f78ca60bdc05d8c1d051513ae1a0883c87b723f44bd43618e6a0d841108c2886c31cd43bc836107b6309c6128c2901a613ac60f890312f50f6e61487790e6a30941b083db0f0e307c481897a89d730945f58c2908e602ec1c6861b19420b8422684530a7e05ec2a985dd12be136c1e383b71a9a21741ff82c9057e18042f3821b186a1c4428d84331539034e6138beb0c3a07d40bd85530bba0d042758be70bc6133c60f877d0ca62b0456185c509b62504180821b0592034a3c3c47301760e3405c81f50bba111463c83510fea19843a88d2513760f1c1db826104e20ffa1edcc2716ee17744ac85e3183e194c276895f12ee13443f0897b15760f6c5a288f910662c4c5a784cd07dd13b625187f508e616821b0cc2903ea154c24b86d709da309405c85c506c213a460f44ed98520a5c61244e98c3602ba1b0c17b0bba1c34481836109d1108e614861b015e307c21144e9918e034e188843e815f0b842a986d7049207d40bd85dd0ca6171414587a113e21904057809f06220afc0698d44852f0a5c60f870d0de10a5e2ee849712be154c36b824903ea194c2e2828b0fea1e845a489f10c8213a4276897b015e0a5a3bccc211192309a275cbeb0c3a0d045f384cf076213aa39bc15113611cd64d28c2918560e4454a87468e670f9c42b46119816184238cc94d08de113238ad05d0e1741c423d459780de0b6a23dc59708f51c167e284c48dd72f0c4398be914b51b8e24e8575117625345b846d9856628c22cfc6d1008911c6238859e8dab309c60f857d16b90e0e1c184948d83421c36846b98ebe241a354c6f911e91a4637c8cdc88533f1c6148b231a6e3fbc7f889810dfa10a462889c48ba3307c06c85d0830b221c0c2828e8c3f103c2fdc825123e0ee42fd459f8b3e0a72302cfe30352253a174c12113a60ba22aad05d0aa9180e7c38c270df2206204ecf73013917ee4328b5708e21b9c14e90870b3d16ae3fe8b5710ca1b9c238908706da167e371804487873fe41e1459d8fda42122cdc59b20ed165e55b88668aab2adc83b45519fd23ffa294cfe7105512d67f38ffe894b187c403400b8016201a238d0bb0e290b0e85d82c2808b42ec022445da17a0b0a0e8d0bd0089071e3c38c2a834f07440e34159834e068c0ac44578f4a2e8a1cfc39f185510d63548c2a883f23cc615414190ee050203ec5fb00f9084e650821285b300442cb41c18382309a0e6c2d90399106636a8c288807154c25241198232266a1e8c023182d0ec639b8c24873b06944ad4175834605d2110c22118550d9e5088c2a837f17ec0df40b9847202e2186cb6d1849051e0a3860485c3155422b4207893a29120e5c9850395051e0798602807300e4615804910f22f9c3ec81471136191a0a3c039185621e40248c1f01b21c745f38abb18522f3c22c814708f2356c20c8b671671051e01c804918562aec43c871d185211645f38bcf183e309c4bb8ccd122902060a38c208073020401c830d0c3a0b84024871d040e308432e839c861b0204024871d0be608ec600420796a2081a170c0490b56309c1b38b651889099e4738b4f165d00e64568049010200e430e8c2712ee2f7c38e82e08073307c04080490e3a03641338c1f07a20204024871d0806107c5a98c7f00720ec42fc830c883f309c5b28977168608ec43d4403984e2d945a889cd047621ea1e8cc21184e2d444bb87df0092020438e8c1f01b2099c6108c2716a225dc3ef8b65139a08ec43d4267842626f2058c5530fea20e2040c081185202c413387b31841099e4718b510ec6284443a40b1810230a41cc8c1f01b229dc3c68c7316762f7c61040818162309c5b2897718520e6422c8049183e107c6108bab0f4a277c0408c211852172411d82c507a202840bd840304cd107e5b288c914221faa174c2e9160910265b38b4088070c04320420791c621d20f5cf73096902767bd809d1f9d05261a08a5e82831c4448940ff86860d245ae40b180922eac2a8407f983e02c40a4813280fb0b64238404981fe07ac3b186eb00fa07ac43c80ff009230a461081b1040e2e9c66f80a1145d01260f580ff00fe050420184ab178621e44bb8b6515761f645ec86470b26237c47386b90f0e1334547843513821a443ae859d00921de43f2440391861baa0a0c1eb00fe18c45968bc30dd601f443c80ff134226bc538846f0e160504169871918f210cc22e8af714b62f6407f8ba1056207ac38c843319b21bac1a3846f095601f461081b1040e21e44bb8b650a7e164c3238ba70e762ffc46f8cdf12e613343c38403083e020c54782f50f6e1d144ea414181fe213a03fcb2d03d62f0c3758c2100fa06c4103887901fe309c4d089af08de0d1c4b289ff10862ef429f8141174e2e8466f82b117fe0a3c059807f149619820a0c1eb10f223943e640ff83d601f407f88ad1192309a07fc6eb00fa03fc60f807d199e1baa07fcc29165a307c16b80bb01b205042c58c210362081c6668cef08b6040c07f848d081113167b98c271f0e1be465444b59ef60272109cc2b0f3a16ba0f5c6eb18561874313407d80fa1c3444a887911ca086a080c2d7020107064eb894907dd01f644a81c1183e01f437588c9110901f661081c10dd6307c4428977112a173c2a9849708e621e45b28abb03d6))) (q (ReplayFast.packedGroup 6 0x25ec3898827164d12de5858006880708f4330897b0616240c397833c87870e9407180e10add0eae49d83dc873b017c358436384021ca419ac2010d460cd20c3c18d030e0cf425b870086c313dc28284e0862f3aa44c084b1178e3142175c9e701990a1e02f8c0884db17343258b1f039224ec118826d103509d6336833684db37f46fd8b0b0f0a2a920fdc3a50be60eac4b184a916f2278a0f7c061034a1e220f4ca27071e0a320f0c5ff1dce30620e0cc1f1bca28341364037806e072c01b8c2b038232b454a8746838300dc615823b0b5d06a60d489690381072e61585f30476172c1d285b4838b0c2c4818c1f08e602ec3ad86bc833717fc1b440d39bce310c0698dfd1bf62c2c3c2858082e7297c4a9839c80d728dc1b087bc806f2aec01b40658bfa02ec2398bdd09f2305413a87bc806f309c61280370396019460f870d12061bc4446888b09de19444aa81e080cb309c6128037039601940b9888d111613bc328819b184e2304465895500d5066e4aa81e082e7309c4998c2700ca30945b78037014a25ec48087cb16623084201817b0d1a21140f7886102e60b240ed8727184e330c4bb891882e73094613806516de00dc052897b12021f2c5988c2108061a3442281ef10c2072c0b9897b12060c2c10d82d3032a1c446108955198628f449a83a3074e1c9c158869914a105ce4bb891880d701ac0f48918814b18042f9869e806f0c3401b8c1f184e30945d28065014a27fc5008a5e814b00dc60f8c27184a2e942558abb00ca2dbc34b8c0912061c340b9888d06c619444618b45014a0a1c54787db11c223bc5ce85850b4505ce481897a806f309c2cc8037134902f67368dd107663af45b78ea9038a270c6f385150a0e272c3e587a280ff02ec32a84ec806f37441f38ea901b61ccc0ae84a51d6230441df86031d7a3b142ff8c25184e2dbc0328f871cda3b9c60c8cbd0d2207ac5f58a830d521aec6108e5b02f6100c1d98173092e02bc7e28fcf0aa225ec1858903006e0f0c5648b21148e0bac509815f05421b4c3b086ad03f6066c15b80bd184211cc2fe8a3900520c5c521828f01c606dc03f80a682e7309c5f586bb1cb630840f58f731dce3e1c35b863112f601841858de7085e27144618fd11ef632f482a84eb1fb621543f98fe3077232fc80281ed0c463f1418e81f502e500de12484970c3a08ec63d8a9f0be21ec437d83af01f200dc61c87a1051d15465f584ef12aa0e3a1e1c0af1f8a240c48288f91bce10bc4e286ff0aa2309c4bb8b6f168a2d3c5b0850917d64154367882507c20ee41e1869f09de25541c743c38d9e309c1e186fd1fb62f6c5268a4919450f0e82a83c320ba166c4c8847b0fde40141ef46bb876220420f6d06920aa3aa45ab86e70c4621a428a8b1f07ba17340f646b7911622343188a5e83db1bf469b905d132241c4161847b053a41f483f8045162e1b4410081ec8c4741a482a86e706521b0c591908720ba415483486c30e15178e5638b33148e2ae42f1443b96ee10ec4d344c1a0fa29a426084fb854e188a110cb5109f50196613806512161adc1108c288d6f309c0328598838b37440e289c28bc713bc476459fa10e11ea276c75b06391346377876f0ed9122644187e8885f17fc75e8ea91ba20f7420081c5928e18844ba81c50d9910a6474867d16b225ec3e984890f5a20721b0c5fd071a11cc05d85db0b422c043ad831f15960edc5c341c187ba1732069c8a3176227240a340a5984e22fc60f406580ca30ac069823d1852309c1c880a5047a163a052cb6f12ee339c61485dd091617cc615406581a630944468c271116297c0008beb13c21e247e38ea91ba21ccc75883e701b605744418c11094a0efc30185891d7a3b142ff823d1cda40144618361085e10cc7738c1909a2396c1d980650a7e3f1c0f58fcf1ee63dec6138b7720d2154c0bd8f8718c617fc75e8c290bba4154754895f09b60c0c180880506f62e5c7ed88550fe61adc2078fe308521ff45ab893b20ba2f1443483dd132227142cf40659cda37440698c25111a220c75487331d620f9c06d815d18223f1c25283bf0c0616246138beb1116297c4f08789200a0d8411e8ebd1d8a0004461842f16ee255461485ff1dce30642688e5b076610cc2ee8065014a128c329875b09d9029660f8697171602240e089030e1a2e6c2a1835d014a265c164824080cb3f1c0f58fcf1ee63dec6138b7720d2154c0bd8f8718c617fc75e8c290bba4154754895f09b60c0c180880506f62e5c7ed88550fe61adc2078fe308521ff45ab893b20ba2f1443483dd1322271416186fd00ca0db22cfc2c30dfa0a74032c3df00ca167a268c811184d10be2a98c29092e18e436b80af183e1c34481835d0847154c0bd85dd059210ba057c563015d0d866138c2517d6034c446881118410a5e37e81ed87be1672069c73501a6088461440d3984e0a5c1b08c2505a6086c4748c21185207d40b9836103da3094169821b11d2308461480d306c207b461282d3043623a42118c20852f2aec49941ed984e0a5c6148361184a1de461081ed03ea05ca14bcabb126505ce1c6855302f60b4c2ee830d12f6086c378815f0616307c6a68d550eb631a405d8d2d0b8a128c11b81730d7507b63bc8c21185207d4613836103da30943bc8c2118520a5a0f6cb770bc6307c3ad84a3046e) (q (ReplayFast.packedGroup 6 0x3f8c1dc83e1200a09e2026c4f7183e010c0268036815b2b4c260404d984207d42a98c2507d6177455d804d13f62f9c2ac869b068e287450c8a17047a223444584790ca617140b98c59075a0a4c69e826b0ce626ec02f82fb0f9602b45d7825c809b30840fa8553184a17741a3865307a2100c2e2828309461d44228875b009a0f340ff4283871a02ec0bd85dd09b60f3c1e483c104c211441fe82710efd09761c588b28087010c31384f680e730840bd8a248087010c46184f68087010c30780728087010c60f8037185216140398c2511d2097433e8a35038509760398c2511d2307c01b84f7008630a461883a7074619f451a88c914da0ac4141421f85923152016c6850059010e02188c309ed07ee7548dd10b9a12dc0e482b710162fe2021c0730cfa30a402189fb184a23a451a81c394da06f6445869a82af27ec1a0817281ef070c5524043861a01cc1d8821f09ee3094773807311d240140de8e6d1ba239641d987531d520f7401b860f183e07ec3998eb118863df41f380db02ba21b460790551fb63f1416688150b121fec29487fd1576010c7ed8fc518522d4c5cd86771ee6326c4bb8fcf0fe63e240f6404387620d1c1698687074e010c3a8805714aa1dac4458a6c8087010c01b84f7068e30941698c2902ae01cc3078c1f01762aec28283b111d214bc07b876b111629b2021cc25006e13dc1a382d318521aac0ab80730c1e307c05d8abb0a0a0ec447480f70a961dac021888b060633f210fc13114d907b67f181ec81ef0b4c60f847f0616232c07b8b99189602942718c990c8506f618684f7006e01cc61483b1037a30941d883470c1e307c47482d30d0e0e9c10f875100ae295451f876b1116316210fcc25068e1a1c39382d30d56183c60f80bb157614141d8855311d2152c021830301ee1dac4458cfc837b04c453640f785a6307c23f830b11962e6405280f70c8501ce27b803706c6307c0398c29184a240c386834708de2d9c687897b0e4a21044468af103d101ce1868c2509ee01cc24f8363183e30a410f89fb0d36223444581bc843f13dc039854316ce127c1b18c1f12061c348028fc51d5237443998eb107ce036c0ae8c11094a0efc2ff8de51cb628340a38ebd03821b8440a85891cda0ecc610855302f630a482a8fdb1dce1f6c21782c91efa076c02e87fb135214a419487fd12562d5c7b98278837b289c1d640738b3600dc27b834718422d9c1b18c1f12061c342a9817b18522aec0398be7037a2f3410f84db12be10941818123052211bc3a5870708920aac2bc85c704c501ce27b8c2116ce0d8c60f89030e1a40147e28ea91ba21ccc75883e701b6057460884a5077e17fc6f28e5b141a051c75e81c10dc220542c48e6d0766154c0bd8c2920aa3f6c4618ee70fb610bc1648f7d0ff614a43fe85a306c6307c610803709ee240c4bd823d0e1a1f6c164846f1576166c1a3817b185206dc0da8727088a1544000828b00e601d412e8bcd0c020fe417a838e8b47076c02e89a9065224ac5ab8f7304f1048e4a881230ded166e61489ff0aa30d8c60f8a2700c10d8e18684f706c600dc6108c29092e309412485650aa60d1c23c854b036e0ebc2cd81678b0a125c2b2855302f62aec5f3869b0ab22f3411e816712be0d8407c84f309ea0a6432085510645166e23c83211a0116161d489fb18610eae7548c9b159a192c0e483aa86c713dc461803709ee0d1c6108c25157630a41b18be70d3e222c446823d13f611ec5e68c5d16ce154c0bd80bb1506022c1d68c5912820a4c69e8673144e19bc2c9805f0b0a0c2c48288f91182319c61b878f0e7116163ed821f0592109412e80a30d5a1284251833713c50d8e18683628adf241447c86ce8a77421c03b871488f72ed43cf43639ba20f9c75480db0e6605742528eb118220efc75e8ec5017617fc7ed8b67157641a47368e5b076630847e28c2909ee415401b9005184a230c0f08ee7102a16242828a830a763fbc7f8898109620cc418b8a7b14ea24ec7be8a69181e1fec29487fd0a2a0c3c3f98fcf16ae3f8c373836d210e11ec838905d00ee206c6f3870d12060d7416488ef06c6000c2b789108a7730a45418037157602ec6108c2509ee14147e28ea91ba21ccc75883e701b6057460884a5077e39b472d83b31d7a3b140f088150b123b9c4618347200a11fc7ed8b6720d2415441087fd0b0a379c3868a2712061bc41ae872500c21adc1648a1312fa0e3c4978f8915da24ac5ab86e70b360bd4386907d20fe2c5c56f8ae30cc62f3436282410a761e422cdd08708f641c482e8b231fc63f3c18783dd0a0e251c66a89eb1599161682a90051fb63f147548dd10e663ac41f380db02ba304425283bf1cda396c1d98ebd1d8a308427b81e1102a162441087fd1dce230c2178f7d0ff624ac5ab8f7304f115be051811e8a2b2d9c55d89770d6e2d142c9897b0d3e2d3c47c858486db1e2c2e1862284f341a482a86e710d217fc75e8e6d1ba2396c1d98c211d5210bc64d8fcf1fc62c8c82e907113220b0c23d836d20fa41fc0228b150a462c5c368893b0d9a09e42ce4505847a100c27cc0a51495070e0e186cc89ef2694615823b0b5d12de75485cd0c962c7c4248231096d09b6736826c86a7329c1a9864b163e08c460c44ed829a30d20e0cdd1038105961d888e916a2020431281650c52) (ReplayFast.packedGroup 6 0x1ca056c2c911d2076a039ca5d0929010e77385ff1d5237443998eb1002630945b9800505ee3af47628c1913f62f9c0b981f502f618741f380db02ba21b401b8f731ef6303c05e80730dca0dc420081c108f2194c2e2827b158216b43a8869f09f60a4c3d084ef121e010a039cc2500262dcc0b980050c3a2f9c0a68ac10d3e1adc17b8ee70bfe3aa46e887331d623af47628c191cda00dc1a380bd0a6227ec3b48a1d02f616b427d81371cb60ecc12e8a19142a048c7c4888d0a7a0f9c06d815d10da0b3440a8f731ef6303c06680730e0607d42ee8a830aa6185430d906920aa11bc0568b7306020c4c08684db158214c40ab8378815b07fc49d83dd03f611bc0bd80ad00ba297419182bf07c608fa0fdc5fb1fa217340fd8aa51bce1c3445a427b9dce17fc7548dd10e663ac475e8ec5183217740028c2500262dcc0b9855302f600dc1a38e6d09b60ed41e783c91a9a34ec16482e30436396c35b83b304b908fe2eb8453070504de61286b717ce2a0c30788e90bde2fec60f84ef05a611e44ab8047026d05362ee8005184a2dcc0b9855302f6136c1e78d4d059205341a086b70c62250410d414d9cda374401b8013184a2dcc0b98553000a17740bd84db076a0f041e783c91a9a0b8c72d83b3057e0b2405e80f907ce3aa406d873302ba3b9c43682cd0bfe3ac417b8ebd1d8a306440a8f731ef6303c06680730c2a186c30e90691f1209742ee8ee7184a4154237851d043619c415382a9055604641568641127a000c1ee85cd1fa2187c2de85d70e0e12540a68c1e817b004c5b982fb02e501ce5f38b7303ea17742a9817b071606f2002d005061a3af47e3823f1f9e004c6128b7302e630a42ee8037000a0f4400381f50aa617fc7738ea91cda374413d8e5b076609742a3853f080601cc7b982c91ef608d4200842f038202f46f3870d087909ee1718012847f41546148005081e3f6c7e38dd107ce3aa406d873302ba3b9c43682cd002630945b9817302f6177401b83d1000e20542c488210ffa0e3423781f50aa6185430d861d20d23f8c591905d20e20bec186827b1f120b8c11f892b16ae1b9c2cf907f0d6a14942a3853f080601cc15f85d7023a114c235808506b6125213dd07120aa0f9c06d873302ba21b416688150b1220843fe861d1cda2bb44958b570dce26442cf8869058641fc14e8b17162a149417180451276335472d86d11ee60ecc2ce83dd111d08fe7e38f7315b9001e2ff8c251dce3aa46e887331d6230647628ebd11060f6a002cc2500262dcc0b98c2903ea00dc5f3838b1f8e001c0b98c2516e63aa46e887331d620bdc75e8ec5047e396c73683b303c230a40fa8ee704ba3dcc7bd8235085e0f746f38e811d061c3448184d10de209441ae800503fd001e7e79005184a3aa46e887331d620bdc75e8ec503c23f1c1f380db02ba3b9c43680071ee62b72003d069184a004c5b9861d02e608fc72d82f702f6154c61485dd037a0dec13d8f8906822f9c4ac8b770bd600dc3d78fc71ba20f9c75480db0e660574773886d059a3ac475e8ec51cda0ecc0f088150b1217fc82a861f05be41fc58a85230d9a24ec1ee800712063dcc664438b852619845f58b73068e14dc55d8b67144e34f460f805f08f2194c3c888db137509ee7e38dd107ce3aa406d873302ba3b9c43682cd1d623af47628e6d0766078440a85891852415401b8aed0c3e0b7c83f8b17162a148c292893b19aa0f7413d437b82e6004c5b982fb185106f630e853f09b60c0c1b1802503790d8e41e888d09de31641bd42df9f8e30a482a861f20fe2c5c29282df104a1ff414142fb8bba14fc4af42f7910623f44bd4283a0aa247c37f8b5716461b9c82e8869132211c2003c6cd047e396c61285ff1dce3aa47368dd104f63e247b980071bce1c342688663085a1db423686f313c109ee7b985cc84bb3b9c01b8ea91f120c3c1ee8507128e335456a423f85c6004a0b9c01305c6308205cc417092101363068746808f307c02880330c0d010e4ab8a9c804f02e450f4013806e13dc0218013004e308461283eb11d21f6c47e83470c1e307c18584790b42038c17b4027905a0d1c61284970aca0fac2ee85530c6a2d2436b800d0cc202bc2118617183d004e27b8043008e13dc013849f008600dc61283eb0026183c12e8c208027010c01b84f7183e013401b8043004e13dc17081f5093e26d42a9817b08f20e641a3827906be05cc009823f10de06d415f8b4902b615344384173889e0f1c6a6404d82e63082013c04d0c1e308401b804309ee30941f5825d0946240c013427988f21d6c2d040279842010c27b803703ea05ec61283eb0bba2edc3ed85791aaa171450f802706ed09760fa855302f6309448185dd09b61f6c18086f103ff0b242a9817b047a20245278d2d0c81013601b84f7008601340b9cc2507d6053e09883b114d9013627b8043184207d460f8037009a11e41a384a30eb61682026c043184213dc2a98037068e309460f81f507d6194c2e2804d061a30942ee8c2102f6136c18083030996307c23c80bb071a274420180730592057c1ae888d0616335c13d837b09de34f4339805f0e72053c633404d80863084186804d1f8e374475487331d623b9c7368e5b0766034c7b98f7b1bce10bc64d8fcf07ce036c0ae886d181e0b3440a858920aa3f6c42a87f3081e)))) (q (q (ReplayFast.packedGroup 6 0x222c44684ef18b219cc0c6859302f6032e3b9873d043e16da012cc2902e6309455d80cb02f613ec3a3807f0e1a30a47e38005033637441f38ea91ee63b9c4c1817b0bba28348348f89184e415406d834702d2154c32681b105c209e46f282e91d6205744368c63004a01fc30740259cb6311c1de814717620d4c7bd8f9107ba061c7e78dd107ce004c1dd80db141a0ba40ae886d04ca162461383470ada401455d8f89081e0e3403e8825123e0d7c2eb87fd16ae16ac373859f004a41c434d905d111622345918c5903521bfa065cc2500fe30843868abb184e032c09883b118b22a5c0c641a98b9a289c5cd8f9f13260d8a0cdc88311fe0bba0c6cc2111d21c346728b7e830f3aa45668c9b0c9624f41ee41739576230c3a3416791d22d44065895d0c4a207c54c402192fa121a00fc021003e00642ee84fb162205f457441659f120d644c3811a82af3f8c58f894e829b30a42ee809f081a0e341e9414b95062a244c5407f984e0014374807f1856172c6138005183e00d407080e30cd612ca09bc84916520ad431d412fa0fa41fc35a8a090a42052c27640d39d52379c0694123985603840718a630f8d043661088e908fa2a0c33e8b51040618cc086412183e218a2086cc591a1903b675484fd0335034e0908eb11d8a2f1c60c40bd847a08ec34d40a7847a18a203fc005014e01fc0d88abb0e862d9a03fcc25014e2dcc0028c27183e0b5c02d856d0aa605a423c834701da181c03f8937173e09341a2875a815f05ec3208b9f11a213ec11e87cc814f3094610800516e601fe6138abb01960b8c0188c29057a053a021c641049e04ba009c0db0949001600980051856001c656802a800f2b0465b8746800b00140038ac1092e1d1a003c005002600dc0038b730bfa0c8461285650086183c3868903184205ec2a98249008e08f4441888d11160d1c30d861508de0d74164807f105a18e41e8842280ff30a435b832306f201fc08c81d90bc21c7c35280a301e20a4c581877b1496134c05340438aca17f41908c25183e211c61480af047a1adc4418bdd068e186c30a8b8517ae063402140af983e30c41d485fd184a2b3c0578c1f017617f461288e912f620c41858187120102be610817b0aa60d84480897a814f0a242854047984a1c34378404382320a62003cb730026309401b8005000e187402185650aa60bdc1a3817b13f62f9c053870d05a61c4c3888c1f086606ec23c8bcd047a1adc02384e106c227c42798d2e814f2f9c00280370aca309402185530026001c30a861b068e05ec4fd80bd12061bc41ae823d0d6e223416480a7179a13840578262817b010c01b8013184a0014003861d05ee0d1c60f847902cd02be03f850d08cd029e5738ae518be10ca03fc55302f6138403f84f5064501fe0bd8a20808730840098c250762187400389fb038500ce61281651841001e6148005184a00dc5b98007105a00cc307870d120630841ae85530dae07fa019cc25000e220c002803700262dcc11e8c29183e13a461088e9183e11e41a3882d064217f405d8bdd045e01fc028830b0bea1f0c0194007984a001c38686f0800f001401b801316e630a460f80af183e30945b9861d17ce30a461088e907621dac10d8831105a194c185871308661df426782b1067a0a2a002d005006e30940098b73008611bc0038fc5000a05cc2a9817b0c2a186c1a3861d0bfe374475487331d62029c72d80bd0d6e220c446888b1d7a3b140f080d30e1a240c2a3853716ce289c0f4807306ba13bc17a894b015a1e44128828681a741546e883e71d52036c3998ee7059a057443682650b123f6c7c48aed0a521ff465e8ebd1cda0ecc8348c1f1bce10bc7be830f0fe63f3c5ab8fe30dce0db40868fef1fe22604258822914f6206c534853a817b39b46e880a71cb60ecc0218fdb000e3f140028173002630945b986150c36187483483e71d52036c399815d1dce21b41669055006e3ac405e8beb0c620c3455d851512f6018405282c10662307c6f380d3017610bc40a85051efa162414d87fb10420a8c49587fd0bae2d5c373859f20e241745918fe319363f3a086d0550dce21a47368b2320ba41c44c8859f058641f483f829d162a148c022893b0da2206c14b40bd806e30940098b73008611bc00286150c360d1c29b8abb12f602944818c1f0176141414d811917ae181c18980510c81029e17180128087004c5b9853f008501ce54186db0ede029a021c01316e600144fd861d008617842ac40439dce17fc7548dd10e663ac40098c2516e6001417b8ebd1d8a30641f380db02ba21b40038fc500861adc7c48aed1116223416688150b1227ec54181730aa605ec736895f09b60c0c3a5807305c6004a039ce5b07661c0c5f38b730aa605ec30e90691ee63dec7c883ab1f9e01cc0de8abb16ce3164389826b0e1219bc5c64073a0aa20943fe8ea90bf60a0c0d485bc8087004c5b9800513f6187434d4007a00a004c5b98f730a7e4154021840f1fb637441f38ea901b61ccc0ae8ee710da0b340098c2516e605cc0bd85dd006e0f4400388151ef6303c06688210ffa0e3423780050aa6185430d861d20d239b426d83c1079e0f246a6851d05920afc171821b1cb608f435b88830ce20ecc27d82a51f1209ec08c8641127a21243f983dd16ae1734373807720ba41c42cf85d70a8e) (q (ReplayFast.packedGroup 6 0x1be612807e8097063c2ba85cb093208ec2f88047054e1a7446a4027800a309c0128019004615d460f805b0afa009c019875b0642327c2cb8b06804f00140128019004e008a019c1ad040d009e01381af035a1b52013cc1f0afa009c10382d7184e307c23c805b0aea351c09681851a3e02dc4a640278eb606b41034023984a308461380310065007e7548dd101e63ac47628f73184e05945668621039203da00ccc27003230ac0028025185220b424c802280330014613801f18521774012882d184a00640128c29184e20b4002801f004e012c039860e803330840bd8019190e01bc3868d5505921f6c481406f835a06bc36a4019984e30a46108019003a221c0bd882d00a615d4103806f0e1a01d4185809f16a602b43ed409f984e15d40298019003a30844438c2900ea0c2c416820700de1c3451386f106ba01840ff862480ff23fc4f24075831e0812037cc2700a615d460f84790eb60c8464f82db00de04d2039cc2700a6307c23c875b018e01bc07f8492809706e40d68032804f081c3078c1f0eb62a1c025401f985200946138005003e30ac24c882d004730ac2d4805914c5007e0138c250e1a30a42ee8023013e007c15388d10ce2237200fc023004e30943868c2918422d44314823d003d008e0028c290bba00946138511004605ec0d5828f14620c546148c270a0211bc039822f00ea1b8a039cc27064211bc3b384470dc5008e0128511004e30943868c290bba3084474813108fa2d44040817d0762008c62c8a31092e3432011c02310a6064a02ccc270aea01641a480d6804f001460f82d7184e307c23c80271856001402d8c29004a01cc03f824d0066028c0d5828e814730a42ee8c270aea008c18a830111520b6c37180fd0736355a03fcc1f0afa03843ad849d0066321c56c4073984e307c23c857d00b6177424b834700e6038407189c680e709342d0852b0809009e01385bb0049011e2888d1b051d009e5b98c29004a307c002818b0c3a309c2be8399068e278a012c025004e30ac2f9823b0b9616cc003402780fe009c11e8046804f2dcc8028c2700fe009c01282e3184205ec0028c250296022c2378fdb1f123dcc7548dd11cb603cc75883e701b605744c78c1118c6004c1b282651d7a3b1438685ff150641a482a852b0a8a151c30d86150242311c0a380731dce3f1460c83530b123dec42a8f910ffa059c34181db09ca083449583d916ae0e143738acd1f9e3f8c591862320ba244483880a30b3e1c7c1538a0881171c3455d8a8317ce27ec04582b90d3602f423d8c5d179a222c44684ef18b219cc2c980ca8297009430e8b72814f1c34164815f06ba13bc3398d3d0e9216da013c02716e5010e151863a804f3f1c7b98dd107ce3aa400980db004a0b8c72d80f302ba0d94773886d04ca16247c48c63185214ac021817b0bba14fc26d8301000a151c623861b05c2151430e8eb100fe3094386898320d2309c82a840f08de0e340a38231021a3af40538ec505920d4c60c88251ef63e4480287fd0296345c013414b9fb624ac5ab86e7010e167c838905d1826059456689c307122ca41de811d02b62aba043c6c31412052c67240278c36309c0138086821b30a40bd85dd09b60c0438687ff0c56076c21f809f07aa0aec46840cf98520e342ee879315160a3a053c1690bba05ec32681b10aa6309c2b68d5503b6075418889c70ebe069c683409985c63082013c16918522a442ee805900a6271c0138099086e0a941eb4087984e0d1c237856d19162b441fb83f502322352021c02505c63082012c025008608ec615404396e600940028c27184a010c11c82370d72128420140439842009403f8c250e1a029a012c5af16e60014086817b00fe309438680251fb63dcc8348f89184e41546e883e71d52004c06d856d15f6154c0d88043006201cc72d8c4701e63ac40ae836508de0d1c5ba8357131e128c2508ebd182217fc03e8ec504ca318c7738c191ef60bac42a8f9102423f140a380870ba6176425e8b2920fa2b343f98fcf07723f8c8028b5702ce1b9c2cf8659113e41c2043c0050aa606c4613803100fe11bc1a381471dce3e247b98ea91ba2396c0798eb107ce036c0ae8b75131e30446318ebd1d8a0d4c2ff8c191ef63e442b6807d02f6311c386807320aa40143fe8167010e090432c8aa50ee21ddc2728acd099224ac7e783bd03d9010e00281b10aa6309c57d856d02f61c3461485dd08de0d1c170838d0c1e033c03e83d109f6221c0eb867f17ca266c698804282cf309c7c48f731d5237440798eb107ce036c0ae8c1118c63af476283530bfe30647bd8f9100fe283400282c9058e3394194892b16ae188c7f18fcf02ca2b343108aa5165237942f38b1c828f309c02989370b19048661380050ada01f41a3846f0362154c0bd85dd05c20f4427d888703ae19fc5f2899b02dd033e2ee81b10aa605ec61380870cb222f417281db051e069c18980ce821b01fc612870d184e00146108121006204343144121985217742d38c29184230946138147184a3084474867d00fe1c346138afb19ca11f45bf897f12fa04820a3cabb08de0e340b340258b5e01fc5f38025150627ec612870d15760ae40458bcd028e01fc0128c25000a309c0458abb02e62dd43a341738e1a2a0c610847d031a19f4474897f0241051e34f847b18ba) (ReplayFast.packedGroup 6 0x13bc21440758c1e307a039c39716bd01be1f6827480c330a45df871a80bb0cfc4c34059940a1e0a02acc2914261992010cc210cfa23945418a790c660082023c977116e2fac2b0804d157a21dc3cc402793f2009c612804714f20152010cc210cfa23c45a88021051901562f98b63009a068c0d288771899014e6e887330a9e273c6fe8dfb16161e142c04047808e1ee4614404798522dcc3a38ac10ae500ae08c8260804f009c30e800315522d2c20440278006009c61388c31215009e0018aa91696009c5b3880107861642013cc1f0b5e0096513806112fa2e6a011ca8315662ad41468c5914cd0066834863f1311004e2b5807c8013243c290851b0e1d00164468a070ef9000e00185bb0032002403c800500c225541c7400580320024002807912ee07ba002cc25000a00640048003004a05ec61485dd092e159c0d8855305c2257c31c8023188e01f46a284650025009661088c90031008e48185e301e90026001800918560e940734009801200644bb8914801300240f38002801300246128c1f000600140118101131e125c2e5818b0c3a0e9421382430161008e0048a83184a307c0018019000a308433e88e90cd225dc2bd822116a2139c14089a303fa24c410881790f021c4c5a284ef16d630dc5da810109ae296a004c003000a30a40048c2b004a0014612800318520064004849718560e440c585dd183e308433e88e90b1e187412188cd0b062d4410e879502fa008c1cf812319fe1e842b88977168e2c6c33d83030522044436c40258b1e1874466892c8047224c27884dc8027143461485dd188e143c08e8d45010a033c49b84948013307c00180050202309444186a68007000c61585cb001232b425980068013000c61585cb074a157a001c019000625dc48a40038396009400c80030c6201e4030400398520d9c00c8025184a12ac3868c291f8e3dcc6e883e71d52004c06d8005141a00246f282e902ba0d947589055081e25dc4648c211cb6260c1de80ed10be16244618ee718863dec56e882500060094612870d0335000e1ee82351f9e247c1dc802b1842154c0d8817b1852177483e907f161a008c5898003059223841bb805d1026009a015c04711161bc2001d07d20fe2c5c58a866316262c3438680870e721cfc001802b1025011e03c8abb20d240145ab86e70b3e41c482e8c131fb62f9c10c836304ae08ca015c8fb0bda07dc2de4009803200ac615806f00a600940028c250e1a011c0b48f731ba20f9c754801301b6094c1b282d70bfe3af40158c2b00321be482a8473071a0e8c1d3803501760cdc6148fc519fe1d6c3fb8f8700aa1e84541867f103204e480285890eee1d642db8c21059200240bd85530d06076c7588ee709ca083c6088ec5098a306441281eb0ffa3f3c48f8b5700b2022c23a862280df25dc55d88b680b31a2c35f4053804a0014612870d003200ac615805300f2026429585470a7e14dc02c817b184a0b5c2ee887d0996136c02a87a101f202ba02ccc290c620182029c02b1856009400c807911923084029800508e605a42ed81f50eb61112029cc290c620182027c3471496278a023c02b008e0ea44148c24808f00ac6158047157600644bb8b651671011e0158c2b004a00640028c250e1a23fc44180791192263c4558c21185205ec2a982e1118e22f40ed8683019e114c023861b0a7e0432023c1e508e630a405d81cd091a085a019c34b088900ae00280190056172c23983a516ca25dc0278025003200ac6128033008d013e322872109660b5c0e5823b017617cc5bd8a95054e129c14a895d15d61d6c3e58c2115f205ec56d804f0f52243c09280eb09b1013e0278a2a806723fc30e849f097625ea015c019118625dc4ce4025803200cc0128b6512ee339a012c02518560e94015404b8aae136c27080f90a320a3a023cbeb100500ce0128c2b0c3a17cc2f44025803200944bb8914804f1b0c50489dd114a0532012cc1f0032001461280250c620b5c0b48033184205ec28981b108e60b6419b8027047a220c27788c516ca2aec69e805f12de0cac48b875b14ba1fd43a88a6101521e8c14787cb011e21745794027800a05a402382d9066e307c05d847311860b5c0128c2500960b4c3898711086a10cc05280271249012e55d8005004a00cc61080190a26011c025816905b20cdc60f80bb08e6230c0d8817b05ae1a7c052874f124a057c0ed80531545009e398802680a7078c5d9404b918600944c78c24808f309400c80250c62052461288c303460674446883c80670064464402783061c02012cc1f000a30a401281f502d20b645ad40258032232461040238cfe19f433c8c970f35006601280190b75007e7c48f7301a63dec7c88de71d52374408d801f1616188200cc019000a309c01285750046009c190846f00b2063c0d580730bfa0cdc444808309360d0c1918046804f001401280190046009c612870d184e05ec2ba804b003a014c1058033031e01fc03781af013e12641d780a30542009c5138019004e01d2051c6130c3222e4000831b014e0b6c4cd8b0e813f001400c802302f63094045802680eb3094386872500c2255c0f4406f984a1c3403a830b1122289c392806106ba223462c8ac70faa02b2025c019000a00940118027184a309c0bd806f0356012c045407f847a1bc2039c1ad040d))) (q (q (ReplayFast.packedGroup 6 0x239400c823d0eae307c01388310ed6295402b8816804f000c6128019047a1d5c60f846f000a29e4615897b048e1cb45e1802706160b4c3888765107e02941c980bb009a0ea41aa82b10f8a2f2c557858b149603bc5b384850aa6013c17a808f0c2a14fc2bb8309121e09da002c00500060064612823d185a1c4c388804c80673f6c207892a804b307c2eb814505aa04bc09940059852309454884030031000e00c8003047630aa001c019000600146128033184e2dcc01f8aab004a2a34282403f985200cc6138c2500322a4420140338006123a002c019047600646128003185608f455886c717ce007c0028c5915ae22c2013cc2b0f2e307c4238c3118520ea43968532803300640138c2b16e500b655884ae805730ac6138c290c621b7c5e18a8317d621e4472895912ce27ec56284330c92286c4a0802b028226344ca8a3309fd008e7368dd11cb60ecc3998c2716ee014c01189cf1bce0acc660402b8c6228d452f40198056009c6128019000630ac43c86a6805730940138c2b005a0064001802b00b6018405d84730086309c5f5887900d600ac0138c250032000c016805b00c202ec239855300ca006400180271856309443c8c2d005600b402d806113de0d441698c2708e60e340198beb0e2210cc28e8abf0aa62ddc02185cf147e15044bd85490b260dbc1858905038e0e4c0ca89d900be018c1f7806705ea21740208469076e00fc663406b98521d745968ba5158a1a7c052874f185a0164169830b053629641c980c080cb30ac6138beb10f230b43888433071a14741698abf16ee173c29f897712f6164c1b7830b120a071c1c9819513b2017c1f7845705ea21742ca80c480c301946158be7050a30a461389590aa62ddc5f58879092e30b43888433083e1f14030817480cb30ac6138beb10f213aa030c15115fd016e0158c271842009c61588c880b321e44bd40438032000c61280490056309c0138c2b10f225dc5b787e112f60dbc396883b16c21b1c3d289d90afd00b660f8027185600640018c2510f22394323402b8032000c6128027005630ac43c86a68057309400c8003004e00ac0168a79185621e40218c2b178621e439686c6808702ec596875d158a0ac4052897b14960712016c0271856309400c8003005630a4021802d10f230b4389871108662afc1f582d30aa623944bd8b670a7e0c2c02c8c2b0866000c5f382fd083e29042df4059871a2a441e8831d067a147402c89bb143e1f2c1588181147a26e4300824b115d0166652809307960f1c431402d868e21e4472875715de25ec317830b108e125c31c882d08f21cb42a38aa101aa00b445484ad0736024a016c7a10059010e0138c2b184a00640018035984221e4472872d12f623c45a880810762209c293402b8032000c0138c2b183e131a00cc02718560064612888311fa25ea011ce5b1ba239b41d980f31842014c4e78de70f9e160200ccc250032009c6158bc110f22aac28180b5185a073c00fcb4b17350066037802300ea396c6108043017630940138c2b00b2018430d86150032018430a861b184a009c615802300862aac1a380bb08e615b416b803500b6231400f804305ae231401a8061004e30ac03a8c21004601641a38473184206c4295859916ce051c095401f98522a0c5df893f0a3e01ac3f3834502322fb414f8c490cbe062444589ff09920a341b9829301210066032900507a2103c6e88e6d0766009c6158aab0c7e41a407983e70cce3aa47588c110bfe3af47628ee718323dcc7bd8c0f180e12941b2885f019a215405d8fdb184a2d2c2cc802517363e246f3801f12fe25f4217826d0fe613bc03b8b5712f62f141f2830b10d2421c161829d008a1b4400c905f07be05ec01586fd09f63f1c49e80a5059e170c321406598522a0c5df893f0a3e30ac5df8aab16962e6c4bf897d18b2097c27782b1075225ec052806480df309c247406b98562aac5f586b70c620a344bd80a50562019652581c480c3009c61580751842008c0218c2508e60d1c4e88aab01762d2c5cd897f12fa13bc0308347071a27bc1e88a911532057c32d842280c330a45df893f0ff2029428f8a4b19ad0166618884704920c841d48727066e30a43d08bbf127e0192021cc1f004e0094615403792062fac34b843a8047009c612807f184a009c0118058805717740bd804309f60e2442482af026d008e0118ca100ea30846128027185601cc124806b0176236401b8565005630a45418bbf127e27ec28f8061146e25c41d0806f17d60952035c027183e0094615402b864217f45ee80bb08e6185430d8ca1071a08bc4698051080e102c2fa8387023230d416a83f08047008c0138c2b184e1662011c027184a016457d808300ea308461280271856008c61580ab0055008e6148bbf127e27ec124851f00d6008c1d04083984a009c02c8c25004e307c481870d18561664613833315f6017c3ed8bbb06d61cac305407f891230aa03ec503012d01ce6158bc110f21b1c4f48c2c80b330ac5f38aab16962e6c02c800512fe316427781590fb100ae2b283470ac60924170827906360e5c039859917ae2c041e283c7005500965558b4b004901e66158be715562efc4fd83a080eb009c03e8c25004e30ac03a834708e619f403f82d30e2612fc305807880ff009c0a78c2a80fb309c2cc8c2a80f3) (ReplayFast.packedGroup 6 0xfe022803f0085008601c8021185500b60168c2a811f023c610412b8fe230aa093ca95166904963f88c2a816f0b440014045853a011405b81d0824730ac44686ca807700ec615402f805e30aa01fc0b7007d04865b98c2a806f00dc615411d816e084a08dc0b71611046605b836682230b8c615410d91d630aa078c0f11855040e05b83f2820312ac61540ff934a30aa07ec74f185503ee69c8c2a81f319a461540f78c6230aa07ac0b7065903ce4648c2a81db02dc2dc40eb8b3230aa073ca131855038e4f98c2a81c302dc2af40db8f7630aa06bc38f1855035605b889881a702dc17940cf816e16ca066c5771855032e2c38c2a818f2f6461540c5940230aa061c33b185503065f08c2a817f223461540b593fe30aa052c0b70915024e5628c2a80e3222c615406d9856223450080b48077000c01d806d07522324171869280db00ec05b8abb000614cc46482e3184e00c41a38a3f12fa25fc12f84ef0bc226bc1d1806d18ca01c460f80bb12f60c2c592833d01f6040c3308a6b066d01c65b3890313e628ec3ee87c5101a18b2036cc6f09aa307c48185c080a30cdc139403b95762d9c3a1401d803a006c60f80d900a100be5b9886b02f611bc162809f16e611bc5bc817b058a154c4db803b005e11bc0da85c50e4e0c644538535064500be0ef802f045601c4116806d044e024c56889bf16ce15a417a831905160ac4052823d13761f2c31685d0814b02fc23780a510f2238c3b188310b49029605284410c1e1692052c2cb014a0b4c06c85f6814b338461a85d30552029205fc0830ba230a41c78a3a813f154c01d809f117a0c642e240b791862dca058cc21036a018203ecb230e0601f2057c00f00220d441c04061800630841628060815b2f8c38f40ab8bf22e3a054c4ef1855029e1d18a60814b08dc42540a38332065c595409f83a630cc69440998616240c1c9409782f62b82049c1b701be1dd2048c26f141d023e16281b10cb232ea045c55302f625ac4af40279cda334a011cc270df23e1c7b98fdb18c6008c013840f0e09021e0438823007a01fa043c675104502161a2828a80a3105402885a4807300e40014083871a26ba040cc2905fe1822031c03d18420b1403181dc80ff30842a9863c80fb3f6c5918d37062e27f201cc039184901de2e281d480eb0e5409d400598421f5c28b8a730009018e64081d2806700cc4c38fdb00c501ce5b38293073a1dd2037c17b03a501ae100885b119d00865b78021042901a602f869712c2307a033cc1f184e1a5c5bb85d5171607e2032c0c903a5018e03181b300c9015e7ed892b096a26042588fe3127a015a032cfdb1f8a30a449584b502ae0ca2031cfc515ba261c7e28c29125612d4302820080c3154c0bd8a2d12bd012e025813e80b71a3c20e404984462da2023c37d13e900d63a885c502d9006662c801880571554015803510d2012414e8045008e420c02d859c80bb2f4c360405b8c7e4152005c15300150166605800a805741a401585090b3d015e02e894e80ab0cfc4b6405396de2fd2027c2f117a22bf2024d0890585011e84486d08087421c161403fa10e117201ad05f20e100ae82e87ee804f3374294402399ba208200fc04718490066554801e800b2134428874c8007009c0028019184a000c011823b0055009e00c802716e608ec6154027804e08ec00c4027800a309c0138c2b11923082013c023185600146138c2500062fac00c823d004e0d04267869a804f309c5f5807d0aa608f424b8c2b17ce2ddc55d883d08421f1439b4023804608ec00c40238006309401180351855008e00c823b000630946158023004e001400c823d007e30ac6138b7711ca25ec39689770436173c5b08a3d06de0c2c48282d3038e25540ca89d9181900fe6158003184a1e5a013c7a71a71008e6158c25000a309c001804917d6239400c823d0082008c30a8c23157e0b4c3888c1f086611cc05d8027184a30ac0018019047a008c55f8c1f017611cc0028c270082154c0328005184e16646154027985201644b28b2d0d3e029421a830b06aa1d3c1fc817b02662e64096812708be34841478463018602fc0c980688047000c612804f1852008c1a58053183e015c2398b2d1a15008e0018c25009200146138beb1856013c02a9055007e1be47c38dd107ce1ccc60384a51ee63b9c1dd88191f8a162461486310dbe2a0c8028e6d1fb6239400c823d0086307c05d805705a625042c3802700463af43088ec510da2e446318f7b03d621543f98fcf0ffa2d5c7f1897b0a2a0c2c5e48b990c45014e612870d00a5015e0018c2511ca006411e821a80ab140c02a403f800a309c4bb8003000a309c6128c2b0082013c2cc8497185205ec2a98b7717d600fc02b870d0e22307c02d83a902c5016e2fe8c2917862a0c6138b771246330c54d84f50f7e1b2426f86b30521015e00c8003184a239411e821a804f09f4013404f800a309c4bb8c2b000630940028c270032013c5bb803f0082288c4f783510cc1014e612800311ca006411e821a809f000c61288e5003208f410d4043800630944728019047a1a02020c72d126500fe612800308e6250c3e78c1e804f1f2447e8b7716aa22044208c1f00be10e2010c6950f7500160138005000600846124027804e08ec00c4027800a009c61580030e3a3092013c003184a)) (q (ReplayFast.packedGroup 6 0xd414540cb984a23a43ed403b805200ea00ec0290039010e0148042819300a4091406d805201b2063c02908550316014803a806f00a401b40c3805203da022c029008903060148b34807f00a401f402f805200ba05fc029025500ae014802a805b00a401640b78052263a05ac02912cd02ae0148110815300a455d8c2a814b00a407840a38052156204dc0290201026601480fa812700a4299408f80521f62046c02901cd022e01480e2811300a406b408180522e4a03cc029015101d601480c680e300a461f406b80520312034c0290181019601480be80c300a459b405d805202d202cc02900e1015e0148a0a80933084443808e8053034c003401d966e10ac5be80790006001c61082c502f6154c012895f0116008426d80951a1210fc2e2801d000203940688a530051007659b842b16fa000c03c8c21004a0254003855302f6136c1628021011610fc2e280d101ca00044af801d12f202a43788028803b01e40038c210aa62cdc2158b7d02f6136c0018025012a0b14010808b087e171406880e5000234244af801d00ae26cc34a89ad01520124177405793ae25645bb802912062434357401d966e10ac5be800300f2001c5bb846d003a03dc34a80a900be000c2368c830905007660f84730bbe1e9406c801d183e3084162817b0aa60d3403a802512be022c26d80b1012a0a3c14580c901ca074c084864e8053307c06c8473089a00a40848065051d015604d80248093309c5bb89590616106c00187d100be120a021ca0b140500960bd82c517521bb2010c09b0259001e09085cb047617cc0108007019d00861d280e0803f3094481887f1475006e61081b100c100564fb8002800b001400d861d0102307c00d80391cda309c00f8c29000a005402c8fc51dce309437c80031f0e282c61f806b10320dbc0448fdb011a41540128c27003e30a40028c250102307c05d84730112006c4b283a90c6e000c06c8ce1199a186c61f806d01ee2ddc0468497141617f466180a312ee151c29580f300423084034863502ee01240b04025a0d203dc03689650176017404990050752184430a861b01b211cc6708f7310da0094262802300ae1ff45ab803f12ee010c59a87d901e6164c5de80c101fa308436783ff04520152049cc3f184a01b407b803901261bac615409381260b9a046cc2701d5022600f8c29187e30941428a37083229345248b370986058a040c005184e006c00f8c290c3a0112035cee71ee60eea022c039184a282c2ae8ba50eb9006e0908005195a309c5b781270e85005601c8e6d009e379c62740098ade0cd40d9806a800b00141d2823b0be603d2002c121184a00245058039000a307c481801f1852309c07b8ba517420bba004c003074a040c0048481172a1bd400680150a820352004cc25184e001401c8052800b000c00f8c29003600141d48c2708e6031405a8c2501560ac452f4005803e30a436f80091842006c040801f1852309407c8c3f1416309c02280050f562fac07840059436309461088e3065e30a422188a1000a29f40944045803e30a40048c21184a000c0d181a501b20224185890308e602ec09981430089022600d8c250012308450588e309710116612894100890206612890502490026004801b8006036408e89bc8013000c004801b075211cc37a8c03000501a607780bb000631942398c25184e01a41f7842d05660a3c04c897a804300e45b78c25056e2fd401085fd01760c2c0f980028037309400f816b1851002600f8c29184a05ac612801f18522cdc05d8c2701ee031400180d901860d3c1a583550862116c1d4808116ee30fc50580eb00861f6459a852d0a720dbc30080c7018203f40df84cd19860c9412c808907de0c9c14680a300be01a418387c50b4a006c0bb8305019a002426f40818006007c6148c2501b22b042998541018501766f38c25007239b46558e5b0196297a01bce6d009e00dc6f3401f803e03fc0018459071a017466682d3109e307a02ecc250072000c6138cd106ea1204029401f8232309c00f403f90ca2f14075803f20aa0172033cbd51955013648d812e808301046108c29184a019c5a88d0d11d23094001897f14ee307c481835d0e2e0132033c38d1851012e6148397010101060208aa916961022020cc2501be012c05280411852309406f80670096000c0468a9305621d1c0268abd10ee1e62052cc1f109e1c5c026406781be007c613404b984a03b406f8067033e01046148c25034221640018c1f011a03644bf80070c32172405b83991526174423c824502e202942f2819f0342216460f88e517721c4c02f843d0b4a093402540ed97d6309a06fc0411852172462b800280cf019c613804118520e640018459123a037406f811a80cf010461485c907323094001845918ae03b401c84a709522cf446b844b090228a4029c977183e014c4818ba500cd010609b8003185202841628041184a05ec0868459010218241808d4d0cc227b4320813105a603643788c1e826304d46124041985204dc001800f001a0b140508c25021a04c460f8b81184e01046a64137871a30a209ac8e5027a1f02098cc250e1a1bc2077c0bb08e603ba097cee7183101d603a8a02825b0a9c12d40d38c3a0e942f9849f01a501a60348002814706440bf80a2808b2a0c3a040439502099a020c0411855) (ReplayFast.packedGroup 6 0x200445b2802c8003001c0078c25018a000c435800102d21fd400982cb184216c40bd81b1002a154c25080a716d2190400d820d0ba6007a000c0190bfe005c6128011000200140079005003a3f6c82a8e6d16de054c00580c5016e03046108e5b1d7a094c7b986f912ee01541768365168a2d847e28819169e0034010891b06d21314012809d1fc641a4013802300663fbc7f8898100121ff45ab8a7b013629a46f3803f19563b9c03e4027802e17fc00c800f000a40140008c2500220034834801d1fb6031461080551f8a39b472d80b71d7a2dbc4bb82ed0042009404e8fe302a6094c48d8369098a1be40058f7306ca206482a8bef0ffa24ac5ab8b2300560f7c37e89c5007e003c0088019184a03140618e5b184202dc736907d20fe148c58a893b1dce0f746558067004e379c03c86f0804b00642ff804c804300440008c25001e39b40278b83006e379c660806b0191003600780010022309400180c5184200744358007018617f41248c030b620e8c18f8bcb183e014c5d284810dea151c006401f800608244438b190166104c0aa801e803b001c0108c250022003c002800300c2031c06280c1017a2f3400e4021984a003c0628c20803b007453284a1094616c200fcd130005003e0028c29001e01540558c20801f000c0028001184a0104435801f1852116426a87f506960e34057800f0cc2334460f8a57014224a41648b8b1206022a00fcc250006036460f8903000600142bc8c29014200e406640199d5200160008004802f00047c340118002309a006c003184a28ec032804680033094001800700863084014805518520034000886b0ea100060018043184200a402a8c290002018400f8019047a001c1a3803b005e00442f080a28023000c06e8c21004a01ec07480a70b8a01fa000c003003200a40218c21003e08f45018031000e0154614800d058a005c481803b005e0004001846f01ba308416282cb068e029c189806f0b8a26ec03f80e90e3e09fc134827107f611dc20880ac8003047c14780e9006a0044000822500b601e200cc01f0076000c014801f000e010c6108055185208f4501802100b20194006802f0032000c2378055185205ec2a98017068e151c29b8c59010e0004044803505ea0a3c0ec83788077000c014886b0086308411e8a0300b20194018800700aa30a4006817b058a005c48180c30d2e278420e8087104606d4393803d00c600ec3508b3e8043007c11e80430052001c00183471876308416282cb0aa621ac26a89af105e1c9c5a4807f11ee15a408480ac803f00840018007068e007c67b8ace803f000c01880070086308401480551852003400b89030aba00842f08acf00da01740468b670d6214dc00f82b100be11bc43580848043005c022855d12060bbc0018029008630840128095058a05ec01080551852005c0038049000611bc01480431842009404a82c502f60084018800700aa30a4006801712060d1c1588ba50f8a0a2c19b8719013e0c6417c810906720a3c1128010809302345d08081000202c42d8404592060b4c17740298006001c0148c29002e240c02b883705a60bba014c0c100863084014800300ae02d42378071002e00c44818007068e1bc45b38093177a191c2e080450aba01b4596805d19ee023435885470a6e0ac404c805f0eaa1d140398897068a1b7457a828a8053000c02b80170062240c39d846f00e2001c0218c210aa60d1c0478b670126191c2e0836f008a15740368b2d00d201d402e8cf7011a1ac463c80490052036a024c5470a6e026402f8689150a203c568829108c224e44cf4043808603146144043800e2a44001804311ae000c41b80068087000c00b8903000e010c00b8903017d010e0508237125215e441b40398096000a018c007000600e46108c25006230a405580828073001c001803900a230a432e80a90086000c1a38c2500a230a4018855302d2197403b80488087033c50180610166010a03bcbf1066e128417c405180720152023cc59010d010e11e84f90cc1005e0038003183e036441b8051002e0c2c02180c51851010e02180031842154c614817b0e461c4c3888941014a00042f08071004a314c04a810b00ed010e02c897a802f30a4028830b002e01641774017800601441858c1f019630842a9817b068e024400180510616307c0658c21068e0b5416e84790c2a025c11e805700ca010c00b83130172011c61a806f0186297a04bc30b05dd02466378921022a045c39381d4808f000c23c84550822011a028c0510122031461040918006001c60f80d9106e30a2028c0070006307c06c80970006307c1a3805101b2024204bc8371851024605d858b020e0d544b28c6e80a3000c60f834d068e014411b809680a3014402a80c5185101460018c1f069a0d1c23c80970006154c0bd84a3036a32d403f81050122044a00bc003183e0d341a382c50ba20a3c08f8035021e005c02840978006307c06c80bb00a2041c2c54055812e000a00dc0030072308402a801a8173179c05c4047808e000a037cc270ab60dfa01dc75105161d7c17c401180063084162855300dd003e0018011002e0d3c1f4400d800600340078011007616c2067c00302f60b145018021047a312a066c00311ae2d3411e8928806b000c3308657012a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000880040020000000840020000000000000200880100004a0000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000880040020000000840020000000000000200880100004a0000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000880040020000000840020000000000000200880100004a0000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 55, 58, 76, 87, 91, 101, 157, 170, 175, 205, 218, 231, 235, 250] 0x4000880040020000000840020000000000000200880100004a0000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j11.mp hpred)
